import FormalConjectures.ErdosProblems.«542»

-- The only two sets with pairwise lcm above n and sum of reciprocals above 1: a proof from Mathlib alone.
-- Made by AI agents (Claude) for ckirman01. The same result is claimed on paper by Yang and He.
-- Credit: the sharp bounds for psi and the product over the primes follow the accepted step Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2
-- Source: https://github.com/lefttosolve2/open-math-agents (Apache-2.0)

section -- ClaimStatement
-- The basic definitions of the claim and the joining of its ranges.

/-!
The shared predicate of the body of `claim`.

* `ValidSet n A`       : members in [1, n] and two different members have lcm > n.
* `ClaimAt n`          : the body of `claim` at ONE n: every valid set with sum 1/a > 1 is {2,3,5} or {3,4,5,7,11}.
* `claim_of_claimAt`   : `(forall n, ClaimAt n)` gives the full text of `claim` of public/Challenge.lean (by `Iff.rfl`-style unfolding).
* `claimAt_of_one_mem` : `1 ∈ A` forces `sum <= 1` (A = {1}); used by the joins that treat `1 ∈ A` separately.
* `claimAt_split`      : three ranges (n <= N1, N1 < n <= N2, N2 < n) in the literal statement forms of the range theorems
                         (`forall n A, n <= N -> members -> lcm -> 1 < sum -> A = .. ∨ A = ..`) give `ClaimAt n` for all n.

Measured: `lean` on this file, wall 2 s (Mathlib import included), peak RSS about 1.9 GB.
-/

-- Says that A lies in 1 to n and every two members have a least common multiple above n.
/-- A valid set (members in `[1, n]`, pairwise lcm `> n`). -/
def ValidSet (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)

/-- the body of `claim` at one `n`. -/
def ClaimAt (n : ℕ) : Prop :=
  ∀ A : Finset ℕ, ValidSet n A → 1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}

-- The claim for all n follows from the claim at each single n.
theorem claim_of_claimAt (h : ∀ n, ClaimAt n) :
    ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  fun n A h1 h2 hs => h n A ⟨h1, h2⟩ hs

-- A valid set that contains 1 has a reciprocal sum of at most 1.
theorem claimAt_of_one_mem {n : ℕ} {A : Finset ℕ} (hA : ValidSet n A) (h1 : 1 ∈ A) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have hsub : A ⊆ {1} := by
    intro b hb
    by_contra hne
    have hne' : b ≠ 1 := by simpa using hne
    have := hA.2 1 h1 b hb (Ne.symm hne')
    rw [Nat.lcm_one_left] at this
    exact absurd (hA.1 b hb).2 (not_le.2 this)
  calc ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℚ) / a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = 1 := by simp

-- Joins the claims of three ranges of n into the claim for all n.
/-- three ranges, each in the literal statement form of the range theorems. -/
theorem claimAt_split (N1 N2 : ℕ)
    (hLow : ∀ (n : ℕ) (A : Finset ℕ), n ≤ N1 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11})
    (hMid : ∀ (n : ℕ) (A : Finset ℕ), N1 + 1 ≤ n → n ≤ N2 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11})
    (hTail : ∀ (n : ℕ) (A : Finset ℕ), N2 < n → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}) (n : ℕ) : ClaimAt n := by
  intro A hA hs
  by_cases c1 : n ≤ N1
  · exact hLow n A c1 hA.1 hA.2 hs
  by_cases c2 : n ≤ N2
  · exact hMid n A (by omega) c2 hA.1 hA.2 hs
  exact hTail n A (by omega) hA.1 hA.2 hs
end

section -- GreedyCover
-- The greedy weights that serve small values, checked by the kernel.


/-!
# The greedy cover

Let `1 ∉ A`, `A ⊆ [2, m]`, and let every two members of `A` have a common multiple above `m` only.
Then the multiples in `(h, n]` (`h = n / 2`, `n ≤ m`) of two members never meet.  So weights `y j ≥ 0` with
`a * ∑_(a ∣ j) y j ≥ U` for all `a` (`y` covers `a`) and total `< U` give `∑ 1 / a < 1`.

The weights come from one rule.  Start with `y j = U / j`, rounded up.  Go through `a = h, h - 1, ..., 2`
and give what `a` still misses to its smallest multiple above `h` (or to its largest one up to `n`).
Weights only grow, so at the end every `a` is covered, whatever the numbers are: `go_spec`.
Only the total has to be computed.  `y` is kept as one number with 32-bit digits, digit `j` is `y j`.
-/

namespace GreedyCover
open Finset

-- Computes a number before it passes it on, so that the kernel does it once.
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

-- Computing a number first does not change the result.
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- The unit of the fixed-point numbers of the greedy cover. -/
def U : ℕ := 1000000000

/-- a weight of at least `U / j` -/
def unit (j : ℕ) : ℕ := Nat.succ (Nat.div U j)

def dg (Y j : ℕ) : ℕ := Nat.land (Nat.shiftRight Y (Nat.mul 32 j)) 4294967295

/-- `f 1 + ... + f k` -/
noncomputable def sm (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun k s => force s fun s => Nat.add s (f (Nat.succ k))

/-- the multiple of `a` that gets the missing weight -/
def pick (r : Bool) (n h a : ℕ) : ℕ :=
  bif r then Nat.mul (Nat.div n a) a else Nat.mul (Nat.succ (Nat.div h a)) a

-- The greedy choice of weights from a down to 2, with the total weight as result.
/-- total weight after `a = k + 1, ..., 2`, from total `c` and weights `Y` -/
noncomputable def go (r : Bool) (n h : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun c _ => c) fun k ih c Y =>
    force (Nat.add k 2) fun a =>
      force (Nat.sub (unit a) (sm (fun i => dg Y (Nat.mul (Nat.add (Nat.div h a) i) a))
        (Nat.sub (Nat.div n a) (Nat.div h a)))) fun d =>
      force (Nat.add c d) fun c => force (Nat.add Y (Nat.shiftLeft d (Nat.mul 32 (pick r n h a)))) fun Y => ih c Y

noncomputable def cost (r : Bool) (n : ℕ) : ℕ :=
  force (Nat.div n 2) fun h =>
    force (sm (fun i => unit (Nat.add h i)) (Nat.sub n h)) fun c =>
      force (sm (fun i => Nat.shiftLeft (unit (Nat.add h i)) (Nat.mul 32 (Nat.add h i))) (Nat.sub n h)) fun Y =>
        go r n h (Nat.sub h 1) c Y

/-- the last `m ≤ n + k` that the weights for `n`, with `U / j` added for `n < j ≤ m`, still serve -/
noncomputable def ext : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun n _ => n) fun _ ih n c =>
    force (Nat.succ n) fun n' => force (Nat.add c (unit n')) fun c => bif Nat.blt c U then ih n' c else n

-- Checks k blocks of values from n on and returns the first value not reached.
/-- `k` blocks from `n` on; the result is the first number not reached -/
noncomputable def sweep : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n) fun _ ih n =>
    force (cost false n) fun c => bif Nat.blt c U then force (Nat.succ (ext 60 n c)) ih else
      force (cost true n) fun c => bif Nat.blt c U then force (Nat.succ (ext 60 n c)) ih else n

/-! ### The rule covers -/

theorem sm_eq (f : ℕ → ℕ) (k : ℕ) : sm f k = ∑ i ∈ range k, f (i + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : sm f (k + 1) = force (sm f k) fun s => s + f (k + 1) := rfl
    rw [e, force_eq, sum_range_succ, ih]

theorem sm_Ioc (f : ℕ → ℕ) (h n : ℕ) (hn : h ≤ n) : sm (fun i => f (h + i)) (n - h) = ∑ j ∈ Ioc h n, f j := by
  rw [sm_eq, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, show n + 1 - (h + 1) = n - h by omega]
  exact sum_congr rfl fun i _ => by congr 1; omega

theorem unit_ge (a : ℕ) (ha : 0 < a) : U ≤ a * unit a := (Nat.lt_mul_div_succ U ha).le

def pack (n : ℕ) (y : ℕ → ℕ) : ℕ := ∑ j ∈ range (n + 1), y j * (2 ^ 32) ^ j

theorem pack_lt (n : ℕ) (y : ℕ → ℕ) (hy : ∀ j, y j < 2 ^ 32) : pack n y < (2 ^ 32) ^ (n + 1) := by
  induction n with
  | zero => simpa [pack] using hy 0
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, pow_succ _ (n + 1)]
    have := Nat.mul_le_mul_right ((2 ^ 32) ^ (n + 1)) (Nat.succ_le_of_lt (hy (n + 1)))
    rw [Nat.succ_mul] at this
    rw [mul_comm _ (2 ^ 32)]
    omega

theorem dg_pack (n : ℕ) (y : ℕ → ℕ) (hy : ∀ j, y j < 2 ^ 32) (j : ℕ) (hj : j ≤ n) : dg (pack n y) j = y j := by
  have e : dg (pack n y) j = pack n y / (2 ^ 32) ^ j % 2 ^ 32 := by
    change (pack n y >>> (32 * j)) &&& (2 ^ 32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [e]
  have hB : 0 < (2 ^ 32) ^ j := by positivity
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    simpa [pack] using Nat.mod_eq_of_lt (hy 0)
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack]
    rcases Nat.lt_or_ge n j with h | h
    · obtain rfl : j = n + 1 := by omega
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (pack_lt n y hy), zero_add, Nat.mod_eq_of_lt (hy _)]
    · have h1 : (2 ^ 32) ^ (n + 1) = 2 ^ 32 * (2 ^ 32) ^ (n - j) * (2 ^ 32) ^ j := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have h2 := ih h (by
        change (pack n y >>> (32 * j)) &&& (2 ^ 32 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul])
      rw [h1, ← mul_assoc, Nat.add_mul_div_right _ _ hB, ← mul_assoc, mul_comm (y (n + 1)), mul_assoc,
        Nat.add_mul_mod_self_left]
      exact h2

def go_succ (r : Bool) (n h k c Y : ℕ) : ∃ d, d = unit (k + 2) - sm (fun i => dg Y ((h / (k + 2) + i) * (k + 2)))
    (n / (k + 2) - h / (k + 2)) ∧ go r n h (k + 1) c Y = go r n h k (c + d) (Y + d <<< (32 * pick r n h (k + 2))) := by
  have e : go r n h (k + 1) c Y = force (k + 2) fun a =>
      force (unit a - sm (fun i => dg Y ((h / a + i) * a)) (n / a - h / a)) fun d =>
      force (c + d) fun c => force (Y + d <<< (32 * pick r n h a)) fun Y => go r n h k c Y := rfl
  simp only [force_eq] at e
  exact ⟨_, rfl, e⟩

def go_ge (r : Bool) (n h k : ℕ) : ∀ c Y, c ≤ go r n h k c Y := by
  induction k with
  | zero => exact fun _ _ => le_rfl
  | succ k ih =>
    intro c Y
    obtain ⟨d, -, e⟩ := go_succ r n h k c Y
    rw [e]
    exact le_trans (Nat.le_add_right _ _) (ih _ _)

theorem pick_spec (r : Bool) (n h a : ℕ) (ha : 0 < a) (hah : a ≤ h) (hn : 2 * h ≤ n) :
    a ∣ pick r n h a ∧ h < pick r n h a ∧ pick r n h a ≤ n := by
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.mod_lt n ha
  have h3 := Nat.div_add_mod h a
  have h4 := Nat.mod_lt h ha
  cases r
  · change a ∣ (h / a + 1) * a ∧ h < (h / a + 1) * a ∧ (h / a + 1) * a ≤ n
    rw [Nat.succ_mul, mul_comm]
    exact ⟨Dvd.intro_left _ (by rw [Nat.succ_mul, mul_comm]), by omega, by omega⟩
  · change a ∣ n / a * a ∧ h < n / a * a ∧ n / a * a ≤ n
    rw [mul_comm]
    exact ⟨dvd_mul_right _ _, by omega, by omega⟩

/-- the weights that `go` ends with: at least the ones it began with, total `go ..`, and all of `2, ..., k + 1` covered -/
def go_spec (r : Bool) (n h : ℕ) (hn : 2 * h ≤ n) (k : ℕ) : ∀ (c : ℕ) (y : ℕ → ℕ), k + 1 ≤ h ∨ k = 0 →
    (∀ j, j ≤ h ∨ n < j → y j = 0) → ∑ j ∈ Ioc h n, y j = c → go r n h k c (pack n y) < 2 ^ 32 →
    ∃ z : ℕ → ℕ, (∀ j, y j ≤ z j) ∧ ∑ j ∈ Ioc h n, z j = go r n h k c (pack n y) ∧
      ∀ a, 2 ≤ a → a ≤ k + 1 → U ≤ a * ∑ j ∈ Ioc h n with a ∣ j, z j := by
  induction k with
  | zero => exact fun c y _ _ hc _ => ⟨y, fun _ => le_rfl, hc, fun a h1 h2 => by omega⟩
  | succ k ih =>
    intro c y hk h0 hc hlt
    have hy : ∀ j, y j < 2 ^ 32 := by
      intro j
      by_cases hj : j ≤ h ∨ n < j
      · rw [h0 j hj]; positivity
      · have h1 : y j ≤ ∑ j ∈ Ioc h n, y j :=
          single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_Ioc.2 (by omega))
        have := go_ge r n h (k + 1) c (pack n y)
        omega
    obtain ⟨a, ha⟩ : ∃ a, a = k + 2 := ⟨_, rfl⟩
    have ha0 : 0 < a := by omega
    obtain ⟨p1, p2, p3⟩ := pick_spec r n h a ha0 (by omega) hn
    obtain ⟨p, hp⟩ : ∃ p, p = pick r n h a := ⟨_, rfl⟩
    rw [← hp] at p1 p2 p3
    obtain ⟨s, hs⟩ : ∃ s, s = sm (fun i => dg (pack n y) ((h / a + i) * a)) (n / a - h / a) := ⟨_, rfl⟩
    have hs2 : s ≤ ∑ j ∈ Ioc h n with a ∣ j, y j := by
      rw [hs, sm_Ioc (fun q => dg (pack n y) (q * a)) _ _ (Nat.div_le_div_right (by omega))]
      have h1 : ∀ q ∈ Ioc (h / a) (n / a), dg (pack n y) (q * a) = y (q * a) := fun q hq =>
        dg_pack n y hy _ ((Nat.le_div_iff_mul_le ha0).1 (mem_Ioc.1 hq).2)
      rw [sum_congr rfl h1, ← sum_image (f := y) (g := fun q => q * a)
        fun u _ v _ e => Nat.eq_of_mul_eq_mul_right ha0 e]
      refine sum_le_sum_of_subset fun j hj => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hj
      rw [mem_Ioc] at hq
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨(Nat.div_lt_iff_lt_mul ha0).1 hq.1, (Nat.le_div_iff_mul_le ha0).1 hq.2⟩,
        dvd_mul_left _ _⟩
    obtain ⟨d, hd⟩ : ∃ d, d = unit a - s := ⟨_, rfl⟩
    obtain ⟨y1, hy1⟩ : ∃ y1 : ℕ → ℕ, y1 = fun j => y j + if j = p then d else 0 := ⟨_, rfl⟩
    have hpk : pack n y1 = pack n y + d <<< (32 * p) := by
      simp only [pack, hy1, add_mul, sum_add_distrib, ite_mul, zero_mul]
      rw [sum_ite_eq' (range (n + 1)) p, if_pos (mem_range.2 (by omega)), Nat.shiftLeft_eq, pow_mul]
    have e : go r n h (k + 1) c (pack n y) = go r n h k (c + d) (pack n y1) := by
      obtain ⟨d', h1, h2⟩ := go_succ r n h k c (pack n y)
      rw [← ha, ← hs, ← hd] at h1
      rw [h2, hpk, h1, hp, ha]
    have hsum : ∀ S : Finset ℕ, p ∈ S → ∑ j ∈ S, y1 j = ∑ j ∈ S, y j + d := by
      intro S hS
      rw [hy1, sum_add_distrib, sum_ite_eq' S p, if_pos hS]
    rw [e] at hlt ⊢
    obtain ⟨z, z1, z2, z3⟩ := ih (c + d) y1 (by omega)
      (fun j hj => by rw [hy1]; simp only [h0 j hj]; rw [if_neg (by omega)])
      (by rw [hsum _ (mem_Ioc.2 ⟨p2, p3⟩), hc]) hlt
    refine ⟨z, fun j => le_trans (by rw [hy1]; exact Nat.le_add_right _ _) (z1 j), z2, fun b hb2 hbk => ?_⟩
    rcases Nat.lt_or_ge b a with h1 | h1
    · exact z3 b hb2 (by omega)
    · obtain rfl : b = a := by omega
      refine le_trans (unit_ge b ha0) (Nat.mul_le_mul_left _ (le_trans ?_ (sum_le_sum fun j _ => z1 j)))
      have h5 : ∑ j ∈ Ioc h n with b ∣ j, y1 j = ∑ j ∈ Ioc h n with b ∣ j, y j + d :=
        hsum _ (mem_filter.2 ⟨mem_Ioc.2 ⟨p2, p3⟩, p1⟩)
      rw [h5]
      omega

/-! ### From weights to the sum -/

-- Says that every valid set for m, apart from the two exceptions, has a reciprocal sum above 1.
def GoodAt (m : ℕ) : Prop := ∀ A : Finset ℕ, (∀ a ∈ A, 2 ≤ a ∧ a ≤ m) →
  (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m < Nat.lcm a b) → ∑ a ∈ A, (1 : ℚ) / a < 1

def goodAt_of_cost (r : Bool) (n m : ℕ) (h2 : 2 ≤ n) (hnm : n ≤ m) (hU : cost r n + ∑ j ∈ Ioc n m, unit j < U) :
    GoodAt m := by
  intro A hA hc
  obtain ⟨h, hh⟩ : ∃ h, h = n / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, y = fun j => if h < j ∧ j ≤ n then unit j else 0 := ⟨_, rfl⟩
  have hyu : ∀ j ∈ Ioc h n, y j = unit j := fun j hj => by rw [hy]; exact if_pos (mem_Ioc.1 hj)
  have hY : ∑ j ∈ Ioc h n, unit j <<< (32 * j) = pack n y := by
    rw [pack, ← sum_subset (s₁ := Ioc h n) (fun j hj => mem_range.2 (by have := mem_Ioc.1 hj; omega))]
    · exact sum_congr rfl fun j hj => by rw [hyu j hj, Nat.shiftLeft_eq, pow_mul]
    · intro j _ hj
      rw [hy]; simp only
      rw [if_neg (fun h => hj (mem_Ioc.2 h)), zero_mul]
  have hcost : cost r n = go r n h (h - 1) (∑ j ∈ Ioc h n, y j) (pack n y) := by
    rw [← hY, sum_congr rfl hyu, ← sm_Ioc _ h n (by omega), ← sm_Ioc _ h n (by omega), hh]
    simp only [cost, force_eq]
    rfl
  have hU2 : U < 2 ^ 32 := by decide
  obtain ⟨z, z1, z2, z3⟩ := go_spec r n h (by omega) (h - 1) _ y (by omega)
    (fun j hj => by rw [hy]; exact if_neg (by omega)) rfl (by omega)
  rw [← hcost] at z2
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = fun j => if j ≤ n then z j else unit j := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset ℕ, S = fun a => if a ≤ n then {j ∈ Ioc h n | a ∣ j} else {a} := ⟨_, rfl⟩
  have hSm : ∀ a ∈ A, ∀ j ∈ S a, a ∣ j ∧ h < j ∧ j ≤ m ∧ (j ≤ n ∨ j = a) := by
    intro a ha j hj
    have := hA a ha
    rw [hS] at hj; simp only at hj
    split at hj
    · obtain ⟨h3, h4⟩ := mem_filter.1 hj
      have := mem_Ioc.1 h3
      exact ⟨h4, by omega, by omega, by omega⟩
    · obtain rfl := mem_singleton.1 hj
      exact ⟨dvd_rfl, by omega, by omega, Or.inr rfl⟩
  have hdis : (A : Set ℕ).PairwiseDisjoint S := by
    refine fun a ha b hb hab => disjoint_left.2 fun j hja hjb => ?_
    obtain ⟨d1, p1, -, c1⟩ := hSm a ha j hja
    obtain ⟨d2, -, -, c2⟩ := hSm b hb j hjb
    have h3 := hc a ha b hb hab
    have h4 := Nat.le_of_dvd (by omega) (Nat.lcm_dvd d1 d2)
    have h5 := Nat.le_of_dvd (by omega) d1
    have h6 := Nat.le_of_dvd (by omega) d2
    omega
  have hcov : ∀ a ∈ A, U ≤ a * ∑ j ∈ S a, w j := by
    intro a ha
    obtain ⟨ha2, ham⟩ := hA a ha
    rw [hS]; simp only
    split
    · rename_i han
      have e : ∑ j ∈ Ioc h n with a ∣ j, w j = ∑ j ∈ Ioc h n with a ∣ j, z j :=
        sum_congr rfl fun j hj => by rw [hw]; exact if_pos (mem_Ioc.1 (mem_filter.1 hj).1).2
      rw [e]
      by_cases hah : a ≤ h
      · exact z3 a ha2 (by omega)
      · refine le_trans (unit_ge a (by omega)) (Nat.mul_le_mul_left _ ?_)
        have hm : a ∈ Ioc h n := mem_Ioc.2 (by omega)
        rw [← hyu a hm]
        exact le_trans (z1 a) (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hm, dvd_rfl⟩))
    · rename_i han
      rw [sum_singleton, hw]; simp only
      rw [if_neg han]
      exact unit_ge a (by omega)
  have htot : ∑ a ∈ A, ∑ j ∈ S a, w j < U := by
    rw [← sum_biUnion hdis]
    refine lt_of_le_of_lt (sum_le_sum_of_subset (t := Ioc h m) fun j hj => ?_) ?_
    · obtain ⟨a, ha, hj⟩ := mem_biUnion.1 hj
      obtain ⟨-, p1, p2, -⟩ := hSm a ha j hj
      exact mem_Ioc.2 ⟨p1, p2⟩
    · rw [← sum_Ioc_consecutive w (show h ≤ n by omega) hnm]
      have e1 : ∑ j ∈ Ioc h n, w j = cost r n := by
        rw [← z2]; exact sum_congr rfl fun j hj => by rw [hw]; exact if_pos (mem_Ioc.1 hj).2
      have e2 : ∑ j ∈ Ioc n m, w j = ∑ j ∈ Ioc n m, unit j :=
        sum_congr rfl fun j hj => by rw [hw]; exact if_neg (not_le.2 (mem_Ioc.1 hj).1)
      rw [e1, e2]; exact hU
  have hQ : (U : ℚ) * ∑ a ∈ A, (1 : ℚ) / a ≤ ((∑ a ∈ A, ∑ j ∈ S a, w j : ℕ) : ℚ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_le_sum fun a ha => ?_
    have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by have := (hA a ha).1; omega)
    rw [mul_one_div, div_le_iff₀ ha0, mul_comm ((_ : ℕ) : ℚ)]
    exact_mod_cast hcov a ha
  have h1 : ((∑ a ∈ A, ∑ j ∈ S a, w j : ℕ) : ℚ) < (U : ℚ) := by exact_mod_cast htot
  by_contra hcon
  have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) (Nat.cast_nonneg (α := ℚ) U)
  rw [mul_one] at h2
  linarith

theorem ext_spec (k : ℕ) : ∀ n c, c < U → n ≤ ext k n c ∧ ∀ m, n ≤ m → m ≤ ext k n c → c + ∑ j ∈ Ioc n m, unit j < U := by
  have base : ∀ n c m, c < U → n ≤ m → m ≤ n → c + ∑ j ∈ Ioc n m, unit j < U := by
    intro n c m hc h1 h2
    obtain rfl : m = n := by omega
    simpa using hc
  induction k with
  | zero => exact fun n c hc => ⟨le_rfl, fun m h1 h2 => base n c m hc h1 h2⟩
  | succ k ih =>
    intro n c hc
    have e : ext (k + 1) n c = bif Nat.blt (c + unit (n + 1)) U then ext k (n + 1) (c + unit (n + 1)) else n := by
      have e : ext (k + 1) n c = force (n + 1) fun n' => force (c + unit n') fun c =>
        bif Nat.blt c U then ext k n' c else n := rfl
      simpa only [force_eq] using e
    rw [e]
    cases hb : Nat.blt (c + unit (n + 1)) U
    · exact ⟨le_rfl, fun m h1 h2 => base n c m hc h1 h2⟩
    · obtain ⟨h1, h2⟩ := ih (n + 1) _ (Nat.le_of_ble_eq_true hb)
      rw [Bool.cond_true]
      refine ⟨by omega, fun m h3 h4 => ?_⟩
      rcases Nat.eq_or_lt_of_le h3 with rfl | h3
      · exact base _ c _ hc le_rfl le_rfl
      · have := h2 m h3 h4
        rw [← sum_Ioc_consecutive _ (Nat.le_succ n) h3, Nat.Ioc_succ_singleton, sum_singleton]
        change c + (unit (n + 1) + ∑ j ∈ Ioc (n + 1) m, unit j) < U
        omega

/-- every `m` that a sweep passes is good; there is nothing else to check -/
theorem sweep_spec (k : ℕ) : ∀ n, 2 ≤ n → ∀ m, n ≤ m → m < sweep k n → GoodAt m := by
  induction k with
  | zero => exact fun n _ m h1 h2 => absurd h1 (not_le.2 h2)
  | succ k ih =>
    intro n hn m h1 h2
    have key : ∀ r, Nat.blt (cost r n) U = true → m < sweep k (ext 60 n (cost r n) + 1) → GoodAt m := by
      intro r hr h3
      obtain ⟨h4, h5⟩ := ext_spec 60 n _ (Nat.le_of_ble_eq_true hr)
      rcases Nat.lt_or_ge (ext 60 n (cost r n)) m with h6 | h6
      · exact ih _ (by omega) m h6 h3
      · exact goodAt_of_cost r n m hn h1 (h5 m h1 h6)
    have e : sweep (k + 1) n = bif Nat.blt (cost false n) U then sweep k (ext 60 n (cost false n) + 1) else
        bif Nat.blt (cost true n) U then sweep k (ext 60 n (cost true n) + 1) else n := by
      have e : sweep (k + 1) n = force (cost false n) fun c => bif Nat.blt c U then force (ext 60 n c + 1) (sweep k) else
        force (cost true n) fun c => bif Nat.blt c U then force (ext 60 n c + 1) (sweep k) else n := rfl
      simpa only [force_eq] using e
    rw [e] at h2
    cases hf : Nat.blt (cost false n) U
    · rw [hf, Bool.cond_false] at h2
      cases ht : Nat.blt (cost true n) U
      · rw [ht, Bool.cond_false] at h2; omega
      · rw [ht, Bool.cond_true] at h2; exact key true ht h2
    · rw [hf, Bool.cond_true] at h2; exact key false hf h2

-- Says that every value below e is served, apart from the exceptional values.
/-- every `m < e` is served, but for the three numbers that no greedy weights serve -/
def Done (e : ℕ) : Prop := ∀ m, 2 ≤ m → m < e → m ≠ 5 → m ≠ 11 → m ≠ 19 → GoodAt m

-- The chain of greedy checks starts below 2.
theorem Done.start : Done 2 := fun m h1 h2 => absurd h1 (not_le.2 h2)

-- One more kernel sweep moves the served bound forward.
theorem Done.go {a e : ℕ} (h : Done a) (k : ℕ) (w : (Nat.ble 2 a && Nat.beq (sweep k a) e) = true := by decide +kernel) : Done e := by
  rw [Bool.and_eq_true] at w
  intro m h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge m a with h6 | h6
  · exact h m h1 h6 h3 h4 h5
  · exact sweep_spec k a (Nat.le_of_ble_eq_true w.1) m h6 (by rw [Nat.eq_of_beq_eq_true w.2]; exact h2)

-- Steps over one of the values 5, 11 and 19 that greedy weights cannot serve.
theorem Done.skip {a : ℕ} (h : Done a) (w : a = 5 ∨ a = 11 ∨ a = 19 := by decide) : Done (a + 1) := by
  intro m h1 h2 h3 h4 h5
  exact h m h1 (by omega) h3 h4 h5

end GreedyCover
end

section -- GreedyTo298
-- The chain of greedy cover checks for all values below 298.

namespace SmallRange

open GreedyCover

theorem g0 : Done 2 := Done.start
def g1 : Done 5 := g0.go 2
theorem x6 : Done 6 := g1.skip
def g2 : Done 11 := x6.go 4
theorem x12 : Done 12 := g2.skip
def g3 : Done 19 := x12.go 5
theorem x20 : Done 20 := g3.skip
def g4 : Done 118 := x20.go 60
-- The greedy cover works for every value below 298 apart from the three exceptions.
def greedy_covers_below_298 : Done 298 := g4.go 60

end SmallRange
end

section -- SmallListSearch
-- A plain search over lists for the exceptional sets with members up to 19.

/-!
A plain search over lists for the sets with pairwise lcm above `m` and sum of reciprocals above 1.
`232792560` is the lcm of `1, ..., 19`, so the divisions below are exact.
-/

namespace SmallRange

/-- Tries every way to add numbers from `1..k` to the list `c`, and says whether each set found with
sum of reciprocals above 1 is one of the two exceptions. -/
def smallListSearch (m : ℕ) : ℕ → List ℕ → Bool
  | 0, c => Nat.ble (c.map (232792560 / ·)).sum 232792560 || c == [2,3,5] || c == [3,4,5,7,11]
  | k+1, c => smallListSearch m k c &&
      (c.any (fun b => Nat.ble (Nat.lcm (k+1) b) m) || smallListSearch m k ((k+1) :: c))

-- A successful search shows that such a set is one of the two exceptions.
/-- A successful search proves that a set with members up to 19, whose part above `k` is the list `c`,
is one of the two exceptions; `claim_small` uses it for `m = 5, 11, 19`. -/
theorem small_list_search_sound (m : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a ∧ a ≤ 19)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → m < Nat.lcm a b) (hsum : 1 < ∑ a ∈ S, (1 : ℚ) / a)
    (k : ℕ) (c : List ℕ) (hc : c.Nodup) (hcS : c.toFinset = S.filter (k < ·))
    (h : smallListSearch m k c = true) : S = {2,3,5} ∨ S = {3,4,5,7,11} := by
  induction k generalizing c with
  | zero =>
    rw [Finset.filter_true_of_mem fun a ha => (hS a ha).1] at hcS
    subst hcS
    simp only [smallListSearch, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
    rcases h with (h | rfl) | rfl
    · have hdvd : ∀ a ∈ Finset.Icc 1 19, a ∣ 232792560 := by decide
      have e : ((∑ a ∈ c.toFinset, 232792560 / a : ℕ) : ℚ) = 232792560 * ∑ a ∈ c.toFinset, (1 : ℚ) / a := by
        rw [Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a ha => by
          rw [Nat.cast_div_charZero (hdvd a (Finset.mem_Icc.2 (hS a ha))), mul_one_div, Nat.cast_ofNat]
      simp only [List.sum_toFinset _ hc] at e hsum
      have := (Nat.cast_le (α := ℚ)).2 h
      rw [e, Nat.cast_ofNat] at this
      linarith
    · exact .inl rfl
    · exact .inr rfl
  | succ k ih =>
    rw [smallListSearch, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases hk : k+1 ∈ S
    · have hkc : k+1 ∉ c := fun hm => by
        rw [← List.mem_toFinset, hcS, Finset.mem_filter] at hm
        omega
      refine ih ((k+1) :: c) (List.nodup_cons.2 ⟨hkc, hc⟩) ?_ (h.2.resolve_left fun hany => ?_)
      · ext a
        have : a = k+1 → a ∈ S := fun e => e ▸ hk
        simp only [List.toFinset_cons, hcS, Finset.mem_insert, Finset.mem_filter]
        grind
      · obtain ⟨b, hb, hle⟩ := List.any_eq_true.1 hany
        have hne : k+1 ≠ b := fun e => hkc (e ▸ hb)
        rw [← List.mem_toFinset, hcS, Finset.mem_filter] at hb
        exact (hpair _ hk b hb.1 hne).not_ge (Nat.le_of_ble_eq_true hle)
    · refine ih c hc ?_ h.1
      rw [hcS]
      refine Finset.filter_congr fun a ha => ?_
      have : a ≠ k+1 := fun e => hk (e ▸ ha)
      omega

end SmallRange
end

section -- SmallRange
-- The claim for every n up to 297, by the greedy cover.

namespace SmallRange

open GreedyCover

-- The claim for every n up to 297.
def claim_small (n : ℕ) (hn : n ≤ 297) (A : Finset ℕ) (h1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (h2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h3 : 1 < ∑ a ∈ A, (1 : ℚ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  have hne : A.Nonempty := Finset.nonempty_of_sum_ne_zero (zero_lt_one.trans h3).ne'
  set m := A.max' hne with hm
  have hmA : m ∈ A := A.max'_mem hne
  obtain ⟨hm1, hmn⟩ := h1 m hmA
  have hmN : m ≤ 297 := le_trans hmn hn
  have hA1 : m ≠ 1 := by
    intro h
    have : A ⊆ {1} := fun x hx => Finset.mem_singleton.2 (by
      have := A.le_max' x hx
      have := (h1 x hx).1
      omega)
    have := h3.trans_le (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity)
    norm_num at this
  have h2' : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → m < Nat.lcm a b := fun a ha b hb hab => lt_of_le_of_lt hmn (h2 a ha b hb hab)
  have hcert : ¬ GreedyCover.GoodAt m := by
    intro hg
    refine lt_asymm h3 (hg A (fun a ha => ⟨?_, A.le_max' a ha⟩) h2')
    have := (h1 a ha).1
    by_contra hlt
    have ha1 : a = 1 := by omega
    have := h2' a ha m hmA (by omega)
    rw [ha1, Nat.lcm_one_left] at this
    exact lt_irrefl _ this
  have key : m = 5 ∨ m = 11 ∨ m = 19 := by
    by_contra hcon
    exact hcert (greedy_covers_below_298 m (by omega) (by omega) (by omega) (by omega) (by omega))
  refine small_list_search_sound m A (fun a ha => ⟨(h1 a ha).1, le_trans (A.le_max' a ha) (by omega)⟩)
    h2' h3 m [] List.nodup_nil (Finset.filter_false_of_mem fun a ha => (A.le_max' a ha).not_gt).symm ?_
  rcases key with h | h | h <;> rw [h] <;> decide +kernel

end SmallRange
end

section -- WeightedSum
-- The definition of the weighted harmonic sum of a cover.

/-!
The table version of the row sum `coverSum` and the fact `gcd_of_gcd_mul`.  The later files keep the text
`coverSum 6 420 W d t` in their statements.  Imports only Mathlib.
-/

-- The weight that the point m receives from a weight table.
def coverWeight (q P n : ℕ) (W : ℕ → ℕ → ℚ) (m : ℕ) : ℚ := W (Nat.gcd m P) (q * n / m) / m

-- The weighted harmonic sum F of divisor d at t, the total weight that the cover collects.
def coverSum (q P : ℕ) (W : ℕ → ℕ → ℚ) (d t : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (t / q), W (Nat.gcd (d * j) P) (t / j) / j

-- A gcd identity for nested greatest common divisors.
theorem gcd_of_gcd_mul (a P j : ℕ) : Nat.gcd (Nat.gcd a P * j) P = Nat.gcd (a * j) P := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left a P) j)) (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h := gcd_mul_dvd_mul_gcd P a j
    have h2 : Nat.gcd P a * Nat.gcd P j ∣ Nat.gcd a P * j := by
      rw [Nat.gcd_comm P a]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_comm (a * j) P]
    exact dvd_trans h h2
end

section -- TableWeights
-- The weights of table 4b.

/-!
# TableWeights
-/

-- The rows of table 4b as runs of values, one row for each divisor.
def weightRows : List (Nat × List (Nat × Nat)) := [
  (1, [(1000001, 6), (522001, 2), (22001, 6), (188667, 1), (22001, 15), (238667, 4), (172409, 2), (22001, 6), (0, 2), (27778, 4), (0, 1), (13714, 1), (8136, 4)]),
  (2, [(1000001, 1), (2000001, 2), (1333335, 1), (1000001, 2), (0, 18), (121361, 3), (0, 3), (196874, 3), (43222, 1), (58965, 2), (13015, 3), (45156, 5), (117648, 1), (0, 3), (83334, 1), (70803, 1), (105264, 1), (0, 3)]),
  (3, [(1000001, 1), (1500001, 3), (1000001, 2), (0, 4), (250001, 2), (0, 2), (166667, 1), (39388, 1), (0, 2), (28392, 1), (0, 15), (86333, 2), (23649, 2), (0, 1), (57464, 1), (0, 2), (96681, 1), (51836, 1), (2381, 2), (27778, 2), (0, 2), (67061, 2), (0, 2)]),
  (4, [(2000001, 3), (1000001, 3), (0, 24), (121094, 2), (114113, 1), (73481, 1), (46643, 2), (0, 3), (34093, 2), (7059, 2), (9790, 1), (10494, 1), (16260, 2), (0, 1), (5453, 1), (0, 5)]),
  (5, [(1000001, 2), (1331294, 2), (1192405, 1), (1123837, 1), (0, 3), (47320, 1), (0, 2), (371567, 2), (190338, 1), (0, 1), (31328, 2), (0, 3), (35490, 3), (49091, 2), (91364, 4), (217496, 2), (0, 1), (52, 1), (0, 3), (26892, 1), (24284, 1), (0, 3), (9329, 1), (0, 1), (27778, 1), (0, 2), (16523, 1), (60022, 1), (0, 5)]),
  (6, [(2000001, 2), (1500001, 2), (1000001, 2), (250001, 2), (0, 2), (250001, 2), (0, 4), (35298, 1), (0, 7), (152998, 1), (0, 2), (26259, 1), (9845, 1), (0, 1), (21485, 1), (0, 3), (13810, 2), (3476, 1), (0, 2), (48824, 1), (26435, 1), (3907, 1), (0, 2), (5234, 1), (0, 3), (83334, 1), (61830, 1), (57380, 1), (44572, 1), (0, 2)]),
  (7, [(1052858, 2), (1091905, 1), (1000001, 3), (560538, 2), (0, 1), (33139, 1), (0, 4), (84429, 1), (29430, 1), (0, 2), (84906, 1), (0, 1), (16943, 1), (4780, 1), (0, 2), (1582, 1), (46165, 1), (32396, 1), (19114, 1), (0, 2), (122628, 1), (115489, 3), (147075, 2), (114018, 1), (838, 1), (0, 1), (7473, 1), (30409, 1), (7473, 1), (2282, 2), (36711, 1), (41902, 1), (46958, 2), (65591, 1), (89947, 1), (30560, 4)]),
  (10, [(2000001, 2), (2014951, 1), (1000001, 3), (0, 3), (17452, 1), (0, 3), (434992, 1), (300817, 1), (0, 9), (96368, 1), (58939, 1), (60560, 1), (2386, 1), (0, 1), (8059, 1), (149786, 1), (133025, 2), (45249, 1), (58965, 2), (34240, 1), (28095, 1), (0, 1), (18292, 1), (0, 3), (19061, 1), (70965, 1), (51357, 1), (0, 1), (14573, 1), (12531, 1), (0, 1), (40237, 1), (9141, 2), (0, 1)]),
  (12, [(1500001, 1), (2000001, 1), (1500001, 2), (1000001, 2), (250001, 2), (0, 2), (250001, 2), (0, 12), (16271, 1), (0, 4), (5588, 1), (0, 4), (34343, 1), (16667, 1), (0, 6), (35840, 1), (0, 1), (12364, 1), (0, 3), (1121, 1), (0, 1), (9744, 1), (0, 3)]),
  (14, [(1200581, 1), (2321656, 1), (2146708, 1), (1758504, 1), (1331478, 1), (1390337, 1), (300259, 1), (266373, 1), (0, 13), (45246, 3), (89447, 1), (78142, 2), (45503, 2), (0, 1), (116575, 2), (135923, 1), (14085, 1), (45951, 2), (0, 3), (40879, 1), (12218, 1), (0, 3), (2612, 1), (53680, 1), (0, 2), (7177, 1), (5517, 1), (39978, 1), (50469, 1), (6920, 1), (0, 1)]),
  (15, [(1000001, 1), (1500001, 1), (1787321, 1), (1393531, 1), (1000001, 2), (250154, 1), (250001, 1), (0, 1), (46077, 1), (0, 4), (159616, 1), (0, 3), (28392, 1), (0, 2), (31750, 1), (35490, 2), (0, 2), (6038, 1), (0, 5), (31708, 1), (0, 1), (75217, 1), (59203, 1), (0, 3), (21740, 1), (0, 3), (5687, 1), (0, 4), (20098, 1), (0, 1), (9772, 2), (0, 2)]),
  (20, [(2000001, 3), (1000001, 3), (0, 15), (11112, 3), (0, 2), (33548, 1), (35415, 1), (0, 2), (52857, 2), (16667, 1), (11436, 1), (9260, 2), (0, 3), (8447, 1), (0, 2), (32004, 1), (0, 2), (5087, 1), (0, 2), (13899, 1), (0, 1), (4644, 1), (0, 3)]),
  (21, [(1021092, 1), (1500001, 1), (1555414, 1), (1500001, 1), (1253297, 1), (1000001, 1), (0, 4), (15574, 1), (0, 3), (159637, 1), (39388, 1), (0, 3), (3423, 1), (0, 7), (84432, 1), (0, 2), (15738, 2), (0, 2), (62684, 2), (0, 3), (25613, 1), (5627, 1), (0, 1), (76723, 1), (31878, 1), (0, 3), (595, 1), (0, 2), (4632, 1), (0, 3)]),
  (28, [(1467257, 1), (2000001, 2), (1127779, 1), (1000001, 2), (266373, 2), (0, 22), (16764, 1), (16411, 2), (0, 1), (16667, 2), (0, 3), (6791, 1), (0, 2), (9552, 1), (0, 4), (3219, 1), (0, 1), (9898, 1), (0, 4)]),
  (30, [(1500001, 1), (2000001, 1), (2014287, 1), (1500001, 1), (1014103, 1), (1000001, 1), (0, 1), (7482, 1), (0, 10), (98007, 1), (0, 7), (19349, 1), (0, 3), (48518, 1), (41443, 1), (1584, 1), (0, 1), (11316, 2), (0, 3), (21277, 2), (0, 1), (95074, 1), (71074, 1), (62734, 1), (6620, 1), (4988, 1), (0, 2), (17593, 2), (14959, 1), (22148, 1), (0, 1)]),
  (35, [(1136932, 1), (1346171, 1), (1347960, 1), (1293932, 1), (1121785, 1), (1000001, 1), (349715, 2), (0, 1), (27434, 1), (0, 2), (168743, 1), (210518, 1), (316877, 1), (113271, 1), (117420, 1), (74263, 1), (15761, 3), (0, 1), (165997, 1), (0, 4), (17817, 1), (28788, 1), (0, 1), (84750, 4), (84392, 2), (0, 2), (9210, 1), (10847, 1), (0, 2), (59889, 1), (0, 1), (19002, 1), (0, 1), (24252, 2), (0, 1), (30914, 1), (0, 4)]),
  (42, [(2000001, 3), (1364265, 1), (1000001, 2), (250001, 2), (0, 2), (64397, 2), (0, 9), (45246, 3), (78197, 1), (0, 1), (6529, 1), (0, 7), (16667, 2), (72474, 1), (0, 5), (100587, 1), (0, 2), (8755, 1), (0, 2), (70986, 1), (0, 1), (43860, 1), (0, 3)]),
  (60, [(2000001, 3), (1466668, 1), (1000001, 2), (0, 1), (22223, 1), (0, 14), (11112, 2), (0, 10), (9260, 2), (0, 18)]),
  (70, [(1516668, 1), (2226790, 1), (2000001, 1), (1225778, 1), (1000001, 2), (241667, 2), (0, 2), (21942, 1), (0, 1), (61479, 2), (125368, 1), (0, 6), (13105, 3), (15658, 3), (0, 1), (43143, 1), (0, 1), (50574, 1), (25676, 1), (0, 2), (16667, 2), (0, 4), (56124, 1), (0, 1), (38742, 1), (0, 1), (17643, 1), (3470, 1), (1532, 1), (0, 1), (84251, 1), (0, 5)]),
  (84, [(1500001, 1), (2000001, 1), (1871209, 1), (1500001, 1), (1000001, 2), (250001, 2), (0, 2), (64397, 2), (0, 22), (29776, 1), (16667, 1), (0, 18)]),
  (105, [(1000001, 1), (1500001, 1), (1769916, 1), (1500001, 1), (1053451, 1), (1000001, 1), (438052, 2), (5705, 1), (0, 5), (166667, 1), (7143, 1), (0, 3), (11779, 1), (0, 24), (6947, 1), (0, 9)]),
  (140, [(1516668, 1), (2000001, 2), (1127779, 1), (1000001, 2), (241667, 2), (0, 26), (16667, 2), (0, 18)]),
  (210, [(1123899, 1), (2000001, 2), (1460687, 1), (1000001, 2), (250001, 2), (0, 6), (125368, 1), (0, 6), (13105, 3), (0, 2), (5990, 1), (0, 3), (13267, 2), (7697, 1), (0, 1), (16667, 2), (0, 2), (10177, 1), (0, 5), (3604, 1), (0, 4), (10586, 2), (46312, 1), (43758, 1), (0, 1)]),
  (420, [(1500001, 1), (2000001, 2), (1500001, 1), (1000001, 2), (250001, 2), (0, 26), (16667, 2), (0, 18)])
]

-- The bands of table 4b from 210 on, each with its width and weight.
/-- Class-1 bands `(w, v)` (`d = 1`, `g = 1`): the first band starts at `t = 210`, each band starts where the
last one ends; the band has width `w` and weight `v` (unit 1e-6).  The forms `+w:v` / plain `v` are expanded:
a plain `v` gets the width of the previous band.  1050 bands; the last one ends at `t = 300000`. -/
def weightBands : List (Nat × Nat) := [
  (2, 10761), (3, 14826), (1, 9448), (1, 22182), (3, 15813), (2, 17698), (3, 0), (3, 1158),
  (3, 0), (7, 13960), (2, 16690), (5, 35952), (1, 31839), (6, 7449), (3, 22804), (3, 28359),
  (1, 14982), (1, 8703), (5, 6703), (5, 3398), (5, 0), (1, 14747), (6, 17522), (1, 5035),
  (5, 0), (6, 16765), (1, 0), (1, 893), (5, 0), (3, 16169), (2, 17042), (2, 17914),
  (2, 18034), (2, 21776), (3, 26855), (3, 26862), (1, 11817), (1, 8774), (1, 11967), (1, 11186),
  (7, 7910), (1, 11186), (1, 19060), (5, 18027), (4, 24599), (2, 24838), (6, 26973), (2, 33643),
  (4, 32837), (1, 20471), (5, 15888), (4, 17116), (2, 16394), (2, 3891), (2, 0), (2, 1677),
  (4, 2323), (14, 5702), (2, 11666), (4, 19012), (4, 22709), (2, 22843), (2, 16513), (2, 12996),
  (2, 8167), (6, 7446), (6, 15792), (4, 16992), (2, 19024), (4, 4940), (2, 5554), (2, 5012),
  (4, 5820), (2, 0), (2, 2891), (2, 595), (6, 0), (10, 6880), (2, 8710), (6, 12917),
  (6, 12659), (2, 5388), (4, 0), (10, 7153), (2, 8344), (2, 9281), (4, 9683), (12, 0),
  (2, 258), (4, 0), (2, 16), (2, 0), (2, 4625), (6, 12076), (2, 14076), (2, 12618),
  (2, 11236), (2, 493), (4, 0), (6, 3121), (12, 11987), (6, 20492), (3, 20024), (3, 19445),
  (6, 18686), (6, 23756), (3, 13469), (3, 15564), (12, 19465), (6, 19176), (3, 9763), (3, 9711),
  (3, 13614), (3, 14682), (3, 5387), (3, 4973), (6, 9205), (6, 11410), (6, 10995), (6, 3696),
  (6, 8302), (3, 2129), (3, 113), (12, 0), (3, 2104), (3, 4513), (42, 0), (8, 10825),
  (4, 13104), (12, 12744), (8, 13422), (4, 15111), (4, 20376), (4, 22185), (4, 14953), (4, 14311),
  (8, 14504), (4, 14395), (4, 14225), (4, 6591), (8, 8146), (4, 6869), (4, 7773), (4, 8201),
  (4, 11311), (8, 12245), (4, 6780), (8, 9473), (4, 2974), (4, 4296), (4, 5548), (8, 6564),
  (8, 11923), (8, 17240), (4, 16742), (4, 16441), (16, 16791), (4, 10079), (10, 16171), (5, 12071),
  (5, 10997), (10, 11419), (5, 10344), (10, 11659), (5, 8642), (10, 6656), (5, 8188), (15, 9140),
  (5, 3233), (5, 3501), (10, 5497), (5, 5268), (10, 3510), (5, 8245), (5, 7990), (10, 8702),
  (5, 8715), (10, 6822), (25, 12112), (5, 5454), (6, 5525), (6, 0), (6, 587), (6, 1386),
  (6, 2342), (6, 1677), (6, 3176), (12, 8506), (6, 9421), (6, 10982), (6, 5747), (6, 8282),
  (6, 3107), (6, 2874), (6, 2843), (6, 6239), (6, 1163), (6, 1385), (6, 0), (6, 2326),
  (6, 0), (6, 84), (6, 239), (6, 3338), (6, 2525), (6, 2311), (6, 5093), (6, 6363),
  (6, 10248), (7, 12730), (7, 11054), (14, 9102), (7, 9139), (7, 8363), (7, 10225), (14, 10023),
  (7, 15543), (14, 16444), (14, 14585), (7, 15281), (7, 12182), (7, 12620), (7, 11203), (14, 12742),
  (7, 8450), (28, 7510), (15, 6065), (16, 1915), (8, 3869), (8, 5173), (16, 10284), (8, 11581),
  (8, 8381), (16, 9907), (8, 11604), (8, 12664), (16, 10297), (16, 13330), (16, 9527), (16, 9065),
  (8, 9375), (8, 8809), (9, 5119), (9, 4993), (9, 5345), (9, 6088), (9, 2868), (9, 5702),
  (9, 6685), (9, 4344), (9, 858), (9, 905), (9, 1059), (18, 2613), (9, 2653), (9, 3359),
  (9, 1731), (9, 2499), (9, 3042), (9, 4816), (9, 5877), (10, 7603), (20, 8329), (10, 8645),
  (20, 6079), (20, 2863), (20, 2231), (10, 1148), (20, 3152), (10, 7783), (10, 9354), (10, 10903),
  (10, 11807), (10, 11973), (11, 8952), (11, 9394), (22, 10041), (11, 7926), (11, 9566), (11, 9836),
  (22, 11452), (11, 9160), (11, 6741), (11, 9051), (22, 6783), (34, 7446), (12, 7826), (12, 7915),
  (12, 8825), (12, 5974), (24, 6751), (12, 5837), (24, 7789), (12, 6199), (12, 6084), (12, 7556),
  (24, 7510), (26, 6289), (26, 6223), (13, 6479), (13, 6441), (13, 6693), (13, 8685), (13, 9147),
  (13, 6881), (13, 8169), (13, 8403), (40, 8920), (14, 7459), (14, 7928), (14, 8050), (14, 8152),
  (14, 8050), (14, 6985), (14, 8680), (14, 6402), (14, 6210), (14, 5752), (28, 5634), (15, 7877),
  (15, 7893), (15, 8096), (15, 7177), (15, 5008), (15, 2848), (15, 2972), (15, 830), (15, 2473),
  (15, 3665), (15, 3847), (15, 4474), (32, 6426), (16, 6233), (16, 5378), (16, 5682), (16, 7173),
  (16, 7575), (16, 6142), (16, 6054), (32, 4950), (17, 3981), (17, 3885), (17, 5072), (17, 5530),
  (17, 4543), (34, 6103), (17, 5699), (17, 7628), (17, 7727), (17, 8596), (18, 6666), (18, 6576),
  (18, 5246), (18, 6404), (18, 6803), (18, 6793), (18, 7419), (18, 7823), (36, 7415), (19, 5503),
  (19, 6494), (19, 4931), (19, 6482), (19, 6759), (38, 8001), (19, 6947), (19, 7094), (20, 7901),
  (20, 6474), (20, 6595), (20, 6394), (20, 5256), (20, 5184), (20, 3023), (20, 2953), (20, 4136),
  (21, 4054), (21, 3217), (42, 5250), (21, 3763), (21, 3447), (21, 4067), (21, 3817), (21, 3747),
  (22, 1402), (22, 1491), (44, 4905), (22, 5346), (22, 4165), (22, 2836), (45, 4019), (23, 4321),
  (23, 4708), (23, 4324), (23, 4554), (23, 4207), (94, 4440), (24, 4312), (24, 4508), (24, 4672),
  (24, 3705), (24, 2707), (24, 4076), (25, 3096), (25, 1775), (25, 1346), (25, 3082), (25, 2134),
  (25, 840), (25, 3119), (26, 4570), (26, 3872), (52, 4832), (26, 6010), (52, 6790), (27, 5056),
  (27, 5404), (27, 4429), (27, 3498), (27, 1700), (27, 2393), (28, 3596), (28, 4492), (28, 5592),
  (28, 4420), (28, 3220), (28, 2072), (28, 2932), (29, 4665), (29, 4100), (29, 3524), (29, 1461),
  (29, 2648), (29, 4046), (30, 5435), (30, 5656), (30, 4584), (30, 5147), (30, 5240), (30, 5192),
  (62, 4116), (31, 4031), (62, 4395), (31, 5739), (32, 5637), (32, 4430), (32, 4131), (32, 4460),
  (32, 3619), (32, 3601), (33, 3119), (33, 4559), (33, 5576), (33, 5030), (33, 4483), (34, 2996),
  (34, 3795), (34, 3445), (34, 2656), (34, 3008), (35, 2981), (35, 1915), (35, 1194), (35, 1086),
  (35, 2070), (35, 3956), (36, 4141), (36, 2523), (36, 1432), (36, 526), (36, 489), (74, 741),
  (37, 562), (37, 904), (38, 1236), (38, 2116), (38, 3103), (38, 3467), (38, 2883), (39, 3109),
  (78, 3295), (39, 3146), (39, 4260), (40, 4501), (40, 4670), (40, 3511), (40, 3681), (41, 2703),
  (41, 2774), (41, 3169), (41, 3641), (41, 4260), (42, 5407), (42, 6127), (42, 5090), (42, 4651),
  (43, 3839), (43, 3064), (86, 2182), (44, 1468), (44, 234), (44, 1953), (44, 4728), (45, 4949),
  (45, 5117), (45, 4873), (45, 4686), (46, 4432), (46, 5213), (92, 6009), (47, 6611), (47, 6597),
  (47, 5614), (47, 5055), (48, 5741), (48, 4555), (48, 3964), (48, 4657), (49, 4517), (49, 3452),
  (49, 2764), (49, 2104), (50, 2702), (50, 3275), (50, 2782), (51, 3442), (51, 3744), (51, 3250),
  (51, 2737), (52, 2487), (52, 3355), (52, 2475), (53, 2487), (53, 1980), (53, 824), (107, 0),
  (54, 341), (54, 1044), (55, 1732), (55, 896), (55, 1440), (112, 2569), (56, 2051), (57, 2629),
  (57, 2809), (57, 2436), (57, 2105), (58, 1792), (58, 1840), (58, 2032), (59, 1695), (59, 1354),
  (59, 1664), (60, 1526), (60, 1985), (60, 2149), (61, 3031), (61, 3162), (61, 3416), (62, 2935),
  (62, 1760), (62, 1847), (63, 1782), (63, 1771), (127, 3364), (64, 3298), (65, 3807), (65, 4877),
  (65, 4370), (66, 4046), (66, 3373), (66, 2599), (67, 2619), (67, 2490), (67, 2634), (68, 2721),
  (68, 2987), (69, 3276), (69, 2617), (69, 2583), (70, 2646), (70, 2683), (71, 2139), (71, 1203),
  (71, 1174), (72, 2491), (72, 2841), (73, 3340), (73, 3374), (73, 2798), (74, 3183), (74, 2642),
  (75, 3249), (75, 3357), (75, 2730), (76, 2506), (76, 2593), (77, 2061), (77, 2801), (78, 2388),
  (78, 2330), (78, 2737), (79, 2026), (79, 973), (80, 1295), (80, 1617), (81, 667), (81, 175),
  (81, 225), (82, 0), (82, 1038), (83, 2408), (83, 3396), (84, 3622), (84, 3176), (85, 2826),
  (85, 3179), (86, 3403), (86, 3328), (87, 3583), (87, 4027), (88, 4051), (88, 4085), (89, 3049),
  (89, 2599), (90, 2279), (90, 979), (91, 448), (91, 92), (92, 565), (92, 812), (93, 500),
  (187, 0), (94, 5), (190, 0), (96, 109), (96, 12), (97, 97), (97, 730), (98, 770),
  (98, 447), (99, 1220), (99, 1490), (100, 1348), (101, 1396), (101, 1572), (102, 1784), (102, 1469),
  (103, 2088), (103, 2132), (104, 2674), (105, 3200), (105, 2718), (106, 2765), (106, 3013), (107, 2406),
  (107, 3358), (108, 2809), (218, 3400), (110, 2786), (111, 1930), (111, 2336), (112, 2088), (112, 2512),
  (113, 2961), (114, 3311), (114, 3427), (115, 3179), (116, 2773), (116, 2884), (117, 3019), (117, 2313),
  (118, 977), (119, 897), (119, 1416), (120, 1089), (121, 992), (121, 1376), (122, 1299), (123, 1016),
  (123, 908), (124, 1092), (125, 1081), (126, 639), (126, 1014), (127, 1609), (128, 1637), (128, 1215),
  (129, 1554), (130, 1364), (130, 1501), (131, 789), (132, 1196), (133, 1546), (133, 1017), (134, 1528),
  (135, 1670), (136, 1232), (136, 1423), (137, 1112), (138, 619), (139, 1058), (139, 1317), (140, 1169),
  (141, 778), (142, 394), (143, 0), (143, 641), (144, 459), (145, 439), (146, 1039), (147, 815),
  (147, 954), (148, 994), (149, 842), (150, 882), (151, 758), (152, 851), (152, 1178), (153, 1785),
  (154, 1889), (155, 1709), (156, 1285), (157, 1514), (158, 1626), (158, 1922), (159, 1711), (160, 1517),
  (161, 1903), (162, 2045), (163, 2224), (164, 2325), (165, 1574), (166, 1179), (167, 1114), (167, 1080),
  (168, 1055), (169, 975), (170, 1060), (171, 1134), (172, 1013), (173, 1394), (174, 1607), (175, 1685),
  (176, 1783), (177, 1657), (178, 2463), (179, 2999), (180, 2031), (181, 1429), (182, 1349), (183, 702),
  (184, 664), (185, 492), (186, 1231), (187, 1802), (188, 1126), (189, 749), (190, 740), (191, 872),
  (192, 540), (193, 315), (194, 53), (196, 0), (197, 86), (198, 488), (199, 1439), (200, 1554),
  (201, 1431), (202, 1193), (203, 1250), (204, 1005), (206, 1018), (207, 1001), (208, 823), (209, 858),
  (210, 660), (211, 945), (212, 759), (214, 1299), (215, 890), (216, 400), (217, 550), (218, 542),
  (220, 948), (221, 1159), (222, 834), (223, 979), (225, 1043), (226, 1001), (227, 864), (228, 602),
  (230, 358), (231, 274), (700, 0), (236, 63), (237, 421), (239, 577), (240, 285), (241, 562),
  (243, 649), (244, 692), (245, 1226), (247, 1589), (248, 1396), (250, 1509), (251, 1116), (252, 464),
  (254, 324), (255, 326), (257, 0), (258, 320), (259, 459), (261, 719), (262, 575), (264, 522),
  (265, 617), (267, 925), (268, 839), (270, 823), (271, 911), (273, 1051), (274, 951), (276, 890),
  (277, 884), (279, 1366), (280, 1312), (282, 1668), (283, 1637), (285, 1633), (287, 1702), (288, 1747),
  (290, 1042), (291, 949), (293, 770), (295, 693), (296, 785), (298, 1033), (300, 908), (301, 509),
  (303, 673), (305, 589), (306, 384), (308, 592), (310, 662), (311, 374), (313, 296), (950, 0),
  (320, 205), (322, 272), (324, 441), (326, 374), (327, 263), (660, 0), (333, 67), (335, 312),
  (337, 71), (1364, 0), (346, 60), (348, 79), (350, 0), (352, 273), (354, 115), (356, 26),
  (358, 225), (360, 410), (362, 393), (364, 538), (366, 627), (368, 568), (370, 573), (372, 427),
  (374, 813), (376, 635), (378, 688), (380, 836), (382, 706), (384, 764), (387, 1382), (389, 1296),
  (784, 1390), (395, 1099), (397, 814), (400, 914), (402, 806), (404, 952), (406, 911), (409, 840),
  (411, 963), (413, 847), (415, 723), (418, 455), (420, 450), (422, 213), (425, 280), (427, 427),
  (429, 340), (432, 251), (434, 0), (437, 50), (439, 0), (442, 262), (444, 259), (446, 275),
  (449, 374), (451, 517), (454, 353), (456, 138), (1852, 0), (469, 69), (472, 323), (474, 1100),
  (477, 1354), (480, 1237), (482, 1115), (485, 1004), (488, 1030), (491, 959), (493, 478), (496, 123),
  (499, 426), (502, 532), (504, 406), (507, 172), (6309, 0), (545, 147), (548, 53), (551, 44),
  (554, 0), (557, 362), (560, 460), (563, 528), (567, 334), (570, 199), (573, 395), (576, 577),
  (579, 277), (582, 42), (586, 38), (589, 263), (592, 336), (595, 317), (599, 262), (602, 198),
  (3683, 0), (626, 172), (629, 487), (633, 485), (636, 842), (640, 994), (643, 1116), (647, 726),
  (651, 457), (654, 667), (658, 436), (662, 583), (665, 519), (669, 359), (673, 312), (676, 288),
  (680, 271), (684, 105), (688, 330), (692, 612), (695, 605), (699, 532), (703, 490), (707, 398),
  (711, 425), (715, 413), (719, 121), (723, 110), (727, 35), (731, 96), (735, 85), (1482, 0),
  (747, 103), (751, 165), (756, 130), (3842, 0), (781, 223), (786, 186), (8100, 0), (835, 33),
  (3387, 0), (858, 44), (863, 104), (1741, 0), (878, 40), (882, 37), (3578, 0), (907, 90),
  (912, 160), (917, 270), (922, 370), (928, 79), (933, 55), (938, 58), (943, 146), (948, 190),
  (6788, 0), (991, 9), (997, 174), (1002, 244), (1008, 281), (1014, 339), (1019, 483), (1025, 486),
  (1031, 519), (1036, 647), (1042, 226), (1048, 200), (1054, 376), (1059, 565), (1065, 656), (1071, 686),
  (1077, 370), (1083, 180), (1089, 81), (1095, 103), (15989, 0), (1190, 6), (1197, 0), (1203, 62),
  (1210, 171), (1217, 105), (9981, 0), (1279, 154), (1286, 150), (9205, 0), (1344, 30), (1352, 210),
  (1359, 154), (1367, 104), (28992, 0), (1536, 178), (1544, 235), (1553, 205), (1561, 331), (1570, 342),
  (1579, 335), (1588, 157), (1596, 92), (1605, 280), (1614, 285), (1623, 212), (1632, 192), (1641, 104),
  (1650, 66), (1203, 0)
]

/-! ## Definitions that read the data -/

-- The divisors of 420 in the order of the table rows.
/-- the divisors of 420 in the order of `weightRows` -/
def tableDivisors : List Nat := [1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420]

-- Expands runs of equal values into the list of weights.
/-- expand `(v, n)` runs into the list of weights -/
def expandRuns (r : List (Nat × Nat)) : List Nat := r.flatMap (fun p => List.replicate p.2 p.1)

-- The runs of the row of the divisor d.
/-- the runs of the row of `d` (empty when `d` is not a row) -/
def rowRuns (d : Nat) : List (Nat × Nat) :=
  (weightRows.find? (fun r => r.1 == d)).elim [] (·.2)

-- The weight of the band that holds the point t.
/-- band weight at `t` when the bands start at `pos`: `0` before `pos` and from the end of the last band on -/
def bandValue : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], _ => 0
  | pos, (w, v) :: rest, t => if t < pos then 0 else if t < pos + w then v else bandValue (pos + w) rest t

-- The weight of table 4b in millionths at the divisor g and the point t.
/-- Weight numerator: `W_g(t) = weightMillionths g t / 1000000`.  `6 ≤ t ≤ 59`: row `g`; `g = 1`, `210 ≤ t < 300000`: the
bands; every other `t` has weight 0. -/
def weightMillionths (g t : Nat) : Nat :=
  if g = 1 ∧ 210 ≤ t then bandValue 210 weightBands t
  else if 6 ≤ t ∧ t < 60 then (expandRuns (rowRuns g)).getD (t - 6) 0
  else 0

-- The weight table 4b, the weights that the cover uses.
/-- The weight function for `coverSum 6 420 tableWeight d t`: `tableWeight g t = weightMillionths g t / 1000000`. -/
def tableWeight (g t : ℕ) : ℚ := (weightMillionths g t : ℚ) / 1000000

-- No weight of table 4b is negative.
theorem tableWeight_nonneg (g t : ℕ) : 0 ≤ tableWeight g t := by
  unfold tableWeight; positivity

/-- `coverSum 6 420 tableWeight d t` typechecks -/
example (d t : ℕ) : ℚ := coverSum 6 420 tableWeight d t

/-- the end of the bands: start `210` plus the sum of the widths -/
def t4bBandEnd : Nat := 210 + (weightBands.map (·.1)).sum
end

section -- ScanMachine
-- The general exact scan of a weighted sum with packed numbers.


/-!
# The exact scan

A weight table is a list of step ends `e = (h, T)`: at `s = h` the weight of the class `g` jumps.  The number `T` holds, for
every `g ∣ 420`, the jump times `h` (in units of `10^(-6)`), 40 bits for jumps up and 40 bits for jumps down.
Then `F_d(t) = ∑_j W(gcd(d j, 420), t / j) / j` changes at `t` by `1 / t` times the sum of the jumps of the `h ∣ t`.
A block of 1024 values of `t` is one long number with one slot for each `t`; the jumps are added into the slots, and the
running value (rounded down) goes from slot to slot.
-/

namespace ExactScan
open Finset
open GreedyCover (force force_eq)

noncomputable section

-- The mask of the low 40 bits.
/-- keep 40 bits -/
def mask40 : ℕ := 1099511627775
-- The mask of one slot of 80 bits: 40 for upward and 40 for downward jumps.
/-- one slot: 40 bits for the jumps up, 40 bits for the jumps down -/
def mask80 : ℕ := 1208925819614629174706175
-- The scale of the running value in the scans.
/-- the scale of the running value; `ONE` stands for `1` -/
def scanScale : ℕ := 1099511627776
-- The number that stands for 1 in the running value of the exact scan.
def ONE : ℕ := 1099511627776000000

-- Reads the entry of one divisor from the packed table of a step end.
/-- the entry of `g` in the table `T` of a step end -/
def tableEntry (T g : ℕ) : ℕ := Nat.land (Nat.shiftRight T (80 * g)) mask80

/-- the jumps of one step end `e.1` in the block `s + 1, ..., s + w`, slot after slot, on top of `r` -/
def ev (d s w : ℕ) (e : ℕ × ℕ) (r : ℕ) : ℕ :=
  force (s / e.1 + 1) fun k => Nat.rec (motive := fun _ => ℕ) r
    (fun i r => r + Nat.shiftLeft (tableEntry e.2 (Nat.gcd (d * (k + i)) 420)) (80 * (e.1 * (k + i) - (s + 1))))
    ((s + w) / e.1 - s / e.1)

-- Adds all jumps of one block of values into packed slots.
def blockSlots (d s w : ℕ) : List (ℕ × ℕ) → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun r => r) fun e _ ih r => force (ev d s w e r) ih

/-- the running value after the jump `J` at `N`: up rounded down, down rounded up -/
def step (v N J : ℕ) : ℕ := v + Nat.land J mask40 * scanScale / N - (Nat.shiftRight J 40 * scanScale + (N - 1)) / N

-- Walks through the slots of a block and returns zero when the value falls below one.
/-- `w` steps from slot `i` of `X` on; `0` when the value falls below `1` -/
def run (s X : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ v => v) fun _ ih i v =>
    force (step v (s + 1 + i) (Nat.land (Nat.shiftRight X (80 * i)) mask80)) fun v =>
      cond (Nat.ble ONE v) (force (i + 1) fun i => ih i v) 0

-- Runs the exact scan over k blocks of 1024 values.
/-- `k` blocks of 1024 from `s + 1` on -/
def sweep (E : List (ℕ × ℕ)) (d : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ v => v) fun _ ih s v =>
    force (blockSlots d s 1024 E 0) fun X => force (run s X 1024 0 v) fun v =>
      cond (Nat.beq v 0) 0 (force (s + 1024) fun s => ih s v)

-- Computes every number of a list of pairs before it passes the list on.
/-- give `k` the list with every number worked out -/
def forceL (k : List (ℕ × ℕ) → ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → ℕ) → ℕ) (fun k => k [])
    (fun e _ ih k => force e.1 fun a => force e.2 fun b => ih fun l => k ((a, b) :: l)) l k

-- Computing the list first does not change the result.
theorem forceL_eq (k : List (ℕ × ℕ) → ℕ) (l : List (ℕ × ℕ)) : forceL k l = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons e l ih =>
    have h : forceL k (e :: l) = force e.1 fun a => force e.2 fun b => forceL (fun l => k ((a, b) :: l)) l := rfl
    rw [h, force_eq, force_eq, ih]

/-! ### The sum `F` as a sum over the step ends -/

-- The signed jump of a step end for one divisor.
def val (e : ℕ × ℕ) (g : ℕ) : ℤ := ((tableEntry e.2 g % 2 ^ 40 : ℕ) : ℤ) - ((tableEntry e.2 g / 2 ^ 40 : ℕ) : ℤ)
-- The weight that one step end adds for one divisor.
def stepWeight (e : ℕ × ℕ) (g : ℕ) : ℚ := (val e g : ℚ) / (10 ^ 6 * e.1)
-- The weighted sum written as a sum over step ends.
def stepSum (E : List (ℕ × ℕ)) (d t : ℕ) : ℚ :=
  (E.map fun e => ∑ j ∈ Icc 1 (t / e.1), stepWeight e (Nat.gcd (d * j) 420) / j).sum

/-- A sum over points of a sum over a list is the sum over the list of the sums over the points. -/
theorem swap (E : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ → ℚ) (s : Finset ℕ) :
    ∑ j ∈ s, (E.map fun e => f e j).sum = (E.map fun e => ∑ j ∈ s, f e j).sum := by
  induction E with
  | nil => simp
  | cons e E ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

-- A weight table made of steps has its weighted sum equal to the sum over step ends.
theorem coverSum_eq_stepSum (W : ℕ → ℕ → ℚ) (E : List (ℕ × ℕ)) (h6 : ∀ e ∈ E, 6 ≤ e.1)
    (hW : ∀ g, g ∣ 420 → ∀ s, W g s = (E.map fun e => if e.1 ≤ s then stepWeight e g else 0).sum) (d t : ℕ) :
    coverSum 6 420 W d t = stepSum E d t := by
  unfold coverSum stepSum
  have h1 : ∀ j ∈ Icc 1 (t / 6), W (Nat.gcd (d * j) 420) (t / j) / j =
      (E.map fun e => if j ≤ t / e.1 then stepWeight e (Nat.gcd (d * j) 420) / j else 0).sum := by
    intro j hj
    rw [hW _ (Nat.gcd_dvd_right _ _), div_eq_mul_inv, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro e he
    have h2 := h6 e he
    have hj1 := (mem_Icc.1 hj).1
    have h3 : e.1 ≤ t / j ↔ j ≤ t / e.1 := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega), mul_comm]
    simp only [h3, ite_mul, zero_mul, div_eq_mul_inv]
  rw [Finset.sum_congr rfl h1, swap]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  have h2 : t / e.1 ≤ t / 6 := Nat.div_le_div_left (h6 e he) (by norm_num)
  ext j
  simp only [mem_filter, mem_Icc]
  omega

-- The total jump of the sum at the point N.
/-- the jumps at `N` -/
def jumpAt (E : List (ℕ × ℕ)) (d N : ℕ) : ℤ :=
  (E.map fun e => if e.1 ∣ N then val e (Nat.gcd (d * (N / e.1)) 420) else 0).sum
-- The packed jumps that fall on the point N.
def slot (E : List (ℕ × ℕ)) (d N : ℕ) : ℕ :=
  (E.map fun e => if e.1 ∣ N then tableEntry e.2 (Nat.gcd (d * (N / e.1)) 420) else 0).sum

-- Going from t to t + 1 changes the sum by the jump at t + 1.
theorem stepSum_succ (d t : ℕ) : ∀ E : List (ℕ × ℕ),
    stepSum E d (t + 1) = stepSum E d t + (jumpAt E d (t + 1) : ℚ) / (10 ^ 6 * ((t + 1 : ℕ) : ℚ)) := by
  intro E
  induction E with
  | nil => simp [stepSum, jumpAt]
  | cons e E ih =>
    have key : ∑ j ∈ Icc 1 ((t + 1) / e.1), stepWeight e (Nat.gcd (d * j) 420) / j =
        ∑ j ∈ Icc 1 (t / e.1), stepWeight e (Nat.gcd (d * j) 420) / j +
        ((if e.1 ∣ t + 1 then val e (Nat.gcd (d * ((t + 1) / e.1)) 420) else 0 : ℤ) : ℚ) /
          (10 ^ 6 * ((t + 1 : ℕ) : ℚ)) := by
      have hs : (t + 1) / e.1 = t / e.1 + if e.1 ∣ t + 1 then 1 else 0 := Nat.succ_div
      by_cases hd : e.1 ∣ t + 1
      · rw [if_pos hd] at hs ⊢
        have hm : (e.1 : ℚ) * (((t + 1) / e.1 : ℕ) : ℚ) = ((t + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hd
        rw [← hm, hs, Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
        unfold stepWeight
        rw [div_div, mul_assoc]
      · rw [if_neg hd, add_zero] at hs
        rw [if_neg hd, hs]
        simp
    unfold stepSum jumpAt at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [key, ih, Int.cast_add]
    ring

/-! ### The slots -/

-- Says that a step end is positive and its packed entries are small enough not to overflow.
def SmallEntry (e : ℕ × ℕ) : Prop := 0 < e.1 ∧ ∀ g, g ∣ 420 → tableEntry e.2 g % 2 ^ 40 < 2 ^ 28 ∧ tableEntry e.2 g / 2 ^ 40 < 2 ^ 28

-- A slot splits into its upward and downward parts, whose difference is the jump.
theorem slot_eq_up_down (d N : ℕ) : ∀ E : List (ℕ × ℕ), (∀ e ∈ E, SmallEntry e) →
    ∃ p n : ℕ, slot E d N = p + 2 ^ 40 * n ∧ jumpAt E d N = (p : ℤ) - n ∧ p ≤ 2 ^ 28 * E.length ∧ n ≤ 2 ^ 28 * E.length := by
  intro E
  induction E with
  | nil => intro _; exact ⟨0, 0, by simp [slot], by simp [jumpAt], by simp, by simp⟩
  | cons e E ih =>
    intro h
    obtain ⟨p, n, h1, h2, h3, h4⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hb := (h e List.mem_cons_self).2 (Nat.gcd (d * (N / e.1)) 420) (Nat.gcd_dvd_right _ _)
    unfold slot at h1 ⊢
    unfold jumpAt at h2 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, h1, h2]
    by_cases hd : e.1 ∣ N
    · simp only [if_pos hd, val]
      generalize tableEntry e.2 (Nat.gcd (d * (N / e.1)) 420) = x at hb ⊢
      refine ⟨x % 2 ^ 40 + p, x / 2 ^ 40 + n, ?_, ?_, ?_, ?_⟩
      · have := Nat.mod_add_div x (2 ^ 40)
        rw [mul_add]
        omega
      · push_cast; ring
      · omega
      · omega
    · simp only [if_neg hd]
      exact ⟨p, n, by ring, by ring, by omega, by omega⟩

theorem rec_add (f : ℕ → ℕ) (r n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) r (fun i r => r + f i) n = r + ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.rec (motive := fun _ => ℕ) r (fun i r => r + f i) (n + 1) =
        Nat.rec (motive := fun _ => ℕ) r (fun i r => r + f i) n + f n := rfl
    rw [h, ih, Finset.sum_range_succ]; ring

theorem ev_sum (s0 h : ℕ) (_ : 0 < h) (F : ℕ → ℕ → ℕ) : ∀ w : ℕ,
    ∑ j ∈ Finset.range ((s0 + w) / h - s0 / h), F (h * (s0 / h + 1 + j) - (s0 + 1)) (s0 / h + 1 + j) =
    ∑ p ∈ Finset.range w, if h ∣ s0 + 1 + p then F p ((s0 + 1 + p) / h) else 0 := by
  intro w
  induction w with
  | zero => simp
  | succ w ih =>
    have hs : (s0 + (w + 1)) / h = (s0 + w) / h + if h ∣ s0 + w + 1 then 1 else 0 := by
      rw [← Nat.succ_div]; rfl
    have hle : s0 / h ≤ (s0 + w) / h := Nat.div_le_div_right (by omega)
    rw [Finset.sum_range_succ, ← ih]
    by_cases hd : h ∣ s0 + w + 1
    · rw [if_pos hd] at hs
      have hd' : h ∣ s0 + 1 + w := by rwa [show s0 + 1 + w = s0 + w + 1 by ring]
      rw [if_pos hd', hs, show (s0 + w) / h + 1 - s0 / h = ((s0 + w) / h - s0 / h) + 1 by omega,
        Finset.sum_range_succ]
      congr 1
      have e1 : s0 / h + 1 + ((s0 + w) / h - s0 / h) = (s0 + w + 1) / h := by
        have := Nat.succ_div (a := s0 + w) (b := h)
        rw [if_pos hd] at this
        omega
      have e2 : h * ((s0 + w + 1) / h) = s0 + w + 1 := Nat.mul_div_cancel' hd
      rw [e1, e2, show s0 + 1 + w = s0 + w + 1 by ring]
      have : s0 + w + 1 - (s0 + 1) = w := by omega
      rw [this]
    · rw [if_neg hd] at hs
      have hd' : ¬ h ∣ s0 + 1 + w := by rwa [show s0 + 1 + w = s0 + w + 1 by ring]
      rw [if_neg hd', hs]; simp

theorem ev_eq (d s w : ℕ) (e : ℕ × ℕ) (r : ℕ) (he : 0 < e.1) : ev d s w e r = r + ∑ p ∈ range w,
    (if e.1 ∣ s + 1 + p then tableEntry e.2 (Nat.gcd (d * ((s + 1 + p) / e.1)) 420) else 0) * 2 ^ (80 * p) := by
  unfold ev
  rw [force_eq]
  refine (rec_add (fun i => Nat.shiftLeft (tableEntry e.2 (Nat.gcd (d * (s / e.1 + 1 + i)) 420))
    (80 * (e.1 * (s / e.1 + 1 + i) - (s + 1)))) r _).trans ?_
  congr 1
  simp only [ite_mul, zero_mul]
  rw [← ev_sum s e.1 he (fun p k => tableEntry e.2 (Nat.gcd (d * k) 420) * 2 ^ (80 * p)) w]
  exact Finset.sum_congr rfl fun i _ => Nat.shiftLeft_eq _ _

-- The block function holds the slot of each point in its own digit.
theorem blockSlots_eq (d s w : ℕ) : ∀ (E : List (ℕ × ℕ)) (r : ℕ), (∀ e ∈ E, SmallEntry e) →
    blockSlots d s w E r = r + ∑ p ∈ range w, slot E d (s + 1 + p) * 2 ^ (80 * p) := by
  intro E
  induction E with
  | nil => intro r _; show r = _; simp [slot]
  | cons e E ih =>
    intro r h
    have h1 : blockSlots d s w (e :: E) r = force (ev d s w e r) (blockSlots d s w E) := rfl
    rw [h1, force_eq, ih _ fun e he => h e (List.mem_cons_of_mem _ he), ev_eq _ _ _ _ _ (h e List.mem_cons_self).1,
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [slot, List.map_cons, List.sum_cons, add_mul]

-- Reads one digit back from a number written in base B.
theorem digit (B : ℕ) (w : ℕ) : ∀ f : ℕ → ℕ, (∀ p, f p < B) → ∀ i < w,
    (∑ p ∈ range w, f p * B ^ p) / B ^ i % B = f i := by
  induction w with
  | zero => intro f _ i hi; omega
  | succ w ih =>
    intro f hf i hi
    have h0 := hf 0
    have hB : 0 < B := by omega
    have e : ∑ p ∈ range (w + 1), f p * B ^ p = f 0 + B * ∑ p ∈ range w, f (p + 1) * B ^ p := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [pow_succ]; ring)
    rw [e]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun p => f (p + 1)) (fun p => hf (p + 1)) i (by omega)

/-! ### The running value -/

-- Says that the sum is at least one up to M and gives a lower bound for its value there.
/-- `F_d ≥ 1` on `6, ..., M`, and `v` is a lower bound for `F_d(M)` in the unit `1 / ONE` -/
def CoversUpTo (E : List (ℕ × ℕ)) (d M v : ℕ) : Prop :=
  (∀ t, 6 ≤ t → t ≤ M → 1 ≤ stepSum E d t) ∧ (v : ℚ) ≤ ONE * stepSum E d M

theorem step_ok (E : List (ℕ × ℕ)) (d M v p n : ℕ) (hj : jumpAt E d (M + 1) = (p : ℤ) - n) (hp : p < 2 ^ 40)
    (hv : CoversUpTo E d M v) (h : ONE ≤ step v (M + 1) (p + 2 ^ 40 * n)) :
    CoversUpTo E d (M + 1) (step v (M + 1) (p + 2 ^ 40 * n)) := by
  have e1 : Nat.land (p + 2 ^ 40 * n) mask40 = p := by
    refine (Nat.and_two_pow_sub_one_eq_mod _ 40).trans ?_
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have e2 : Nat.shiftRight (p + 2 ^ 40 * n) 40 = n := by
    refine (Nat.shiftRight_eq_div_pow _ 40).trans ?_
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hp, zero_add]
  unfold step at h ⊢
  rw [e1, e2] at h ⊢
  have hN : (0 : ℚ) < ((M + 1 : ℕ) : ℚ) := by positivity
  have a1 : ((p * scanScale / (M + 1) : ℕ) : ℚ) ≤ (p : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hN]; exact_mod_cast Nat.div_mul_le_self _ _
  have a2 : (n : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) ≤ (((n * scanScale + (M + 1 - 1)) / (M + 1) : ℕ) : ℚ) := by
    rw [div_le_iff₀ hN]
    have h1 := Nat.div_add_mod (n * scanScale + (M + 1 - 1)) (M + 1)
    have h2 := Nat.mod_lt (n * scanScale + (M + 1 - 1)) (by omega : 0 < M + 1)
    have h3 : n * scanScale ≤ (M + 1) * ((n * scanScale + (M + 1 - 1)) / (M + 1)) := by omega
    exact_mod_cast h3.trans (Nat.le_of_eq (Nat.mul_comm _ _))
  generalize p * scanScale / (M + 1) = a at *
  generalize (n * scanScale + (M + 1 - 1)) / (M + 1) = b at *
  have h0 : 0 < ONE := by decide
  have h1 : ((v + a - b : ℕ) : ℚ) = v + a - b := by rw [Nat.cast_sub (by omega), Nat.cast_add]
  have key : ((v + a - b : ℕ) : ℚ) ≤ ONE * stepSum E d (M + 1) := by
    rw [h1, stepSum_succ, hj, mul_add]
    have e3 : (ONE : ℚ) * (((p : ℤ) - n : ℤ) / (10 ^ 6 * ((M + 1 : ℕ) : ℚ))) =
        (p : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) - (n : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) := by
      have : (ONE : ℚ) = scanScale * 10 ^ 6 := by norm_num [ONE, scanScale]
      rw [this]
      push_cast
      field_simp
    rw [e3]
    linarith [hv.2]
  refine ⟨fun t h6 ht => ?_, key⟩
  rcases Nat.lt_or_ge M t with hlt | hle
  · have : t = M + 1 := by omega
    subst this
    have h2 : (ONE : ℚ) * 1 ≤ ONE * stepSum E d (M + 1) := by
      rw [mul_one]; exact le_trans (by exact_mod_cast h) key
    exact le_of_mul_le_mul_left h2 (by exact_mod_cast h0)
  · exact hv.1 t h6 hle

theorem run_ok (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, SmallEntry e) (hl : E.length < 2 ^ 12) (d s w X : ℕ)
    (hX : X = ∑ p ∈ range w, slot E d (s + 1 + p) * 2 ^ (80 * p)) :
    ∀ k i v, i + k ≤ w → CoversUpTo E d (s + i) v → run s X k i v ≠ 0 → CoversUpTo E d (s + i + k) (run s X k i v) := by
  have hlt : ∀ N, slot E d N < 2 ^ 80 := by
    intro N
    obtain ⟨p, n, h1, -, h3, h4⟩ := slot_eq_up_down d N E hE
    rw [h1]; omega
  intro k
  induction k with
  | zero => intro i v _ h _; exact h
  | succ k ih =>
    intro i v hi h hr
    have e : run s X (k + 1) i v = force (step v (s + 1 + i) (Nat.land (Nat.shiftRight X (80 * i)) mask80)) fun v =>
        cond (Nat.ble ONE v) (force (i + 1) fun i => run s X k i v) 0 := rfl
    have hs : Nat.land (Nat.shiftRight X (80 * i)) mask80 = slot E d (s + 1 + i) := by
      refine (Nat.and_two_pow_sub_one_eq_mod _ 80).trans ?_
      have : Nat.shiftRight X (80 * i) = X / 2 ^ (80 * i) := Nat.shiftRight_eq_div_pow _ _
      rw [this, hX]
      simp only [pow_mul]
      exact digit _ w (fun p => slot E d (s + 1 + p)) (fun p => hlt _) i (by omega)
    obtain ⟨p, n, h1, h2, h3, -⟩ := slot_eq_up_down d (s + 1 + i) E hE
    rw [e, force_eq, force_eq, hs, h1, show s + 1 + i = s + i + 1 by ring] at hr ⊢
    rw [show s + 1 + i = s + i + 1 by ring] at h2
    cases hb : Nat.ble ONE (step v (s + i + 1) (p + 2 ^ 40 * n)) with
    | false => rw [hb] at hr; exact absurd rfl hr
    | true =>
      rw [hb] at hr
      have := step_ok E d (s + i) v p n h2 (by omega) h (by rwa [Nat.ble_eq] at hb)
      have := ih (i + 1) _ (by omega) this hr
      rw [show s + i + (k + 1) = s + (i + 1) + k by ring]
      exact this

-- A successful sweep extends the covered range.
theorem sweep_covers (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, SmallEntry e) (hl : E.length < 2 ^ 12) (d : ℕ) :
    ∀ k s v, CoversUpTo E d s v → sweep E d k s v ≠ 0 → CoversUpTo E d (s + 1024 * k) (sweep E d k s v) := by
  intro k
  induction k with
  | zero => intro s v h _; exact h
  | succ k ih =>
    intro s v h hr
    have e : sweep E d (k + 1) s v = force (blockSlots d s 1024 E 0) fun X => force (run s X 1024 0 v) fun v =>
        cond (Nat.beq v 0) 0 (force (s + 1024) fun s => sweep E d k s v) := rfl
    have hX := blockSlots_eq d s 1024 E 0 hE
    rw [zero_add] at hX
    have hrun := run_ok E hE hl d s 1024 _ hX 1024 0 v (by norm_num) h
    rw [e, force_eq, force_eq] at hr ⊢
    generalize run s (blockSlots d s 1024 E 0) 1024 0 v = u at hr hrun ⊢
    cases hb : Nat.beq u 0 with
    | true => rw [hb] at hr; exact absurd rfl hr
    | false =>
      rw [hb, force_eq] at hr
      rw [force_eq]
      have hu : u ≠ 0 := by rintro rfl; exact absurd hb (by decide)
      rw [show s + 1024 * (k + 1) = s + 1024 + 1024 * k by ring]
      exact ih _ _ (hrun hu) hr

end
end ExactScan
end

section -- FastBlockSlots
-- The slots of the scans written with direct Nat operations: the same number as blockSlots, cheaper for the kernel.


namespace FastSlots
open ExactScan
open GreedyCover (force)

noncomputable section

/-- `ExactScan.ev` with `Nat` operations: adds the jumps of one step end in the block on top of `r`. -/
def fastEv (d s w : ℕ) (e : ℕ × ℕ) (r : ℕ) : ℕ :=
  force (Nat.div s e.1) fun q => force (Nat.succ q) fun k => Nat.rec (motive := fun _ => ℕ) r
    (fun i r => Nat.add r (Nat.shiftLeft
      (Nat.land (Nat.shiftRight e.2 (Nat.mul 80 (Nat.gcd (Nat.mul d (Nat.add k i)) 420))) mask80)
      (Nat.mul 80 (Nat.sub (Nat.mul e.1 (Nat.add k i)) (Nat.succ s)))))
    (Nat.sub (Nat.div (Nat.add s w) e.1) q)

/-- The fast slots of a block: the same number as `ExactScan.blockSlots`, for use in the scans. -/
def fastSlots (d s w : ℕ) : List (ℕ × ℕ) → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun r => r) fun e _ ih r => force (fastEv d s w e r) ih

end
end FastSlots
end

section -- ExactScanTable
-- The exact scan set up for table 4b, with its link lemma.


/-!
# The exact scan of table 4b
-/

namespace ExactScan
open Finset
open GreedyCover (force force_eq)

noncomputable section

-- Packs one row of weights into one number, 24 bits each.
/-- a row as one number, 24 bits a weight -/
def packRow : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun a _ ih s => ih (s + 1) + Nat.shiftLeft a (24 * s)
-- The rows of table 4b in packed form.
def packedRows : List (ℕ × ℕ) := weightRows.map fun r => (r.1, packRow (expandRuns r.2) 6)
-- Reads one weight from a packed row.
def weightAt (R s : ℕ) : ℕ := Nat.land (Nat.shiftRight R (24 * s)) 16777215
-- The packed entry for a change of the weight at one step end.
/-- the jump of a step end `h` from weight `a` to weight `b` -/
def packJump (h a b : ℕ) : ℕ := h * (b - a) + Nat.shiftLeft (h * (a - b)) 40
-- The packed jumps of all rows at one step end.
def columnJumps (R : List (ℕ × ℕ)) (h : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun r _ ih => ih + Nat.shiftLeft (packJump h (weightAt r.2 (h - 1)) (weightAt r.2 h)) (80 * r.1)) R
-- The step ends that the bands of the table produce.
/-- the step ends of the bands, as entries of `g = 1` -/
def bandJumps : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ)) (fun s a => [(s, Nat.shiftLeft (packJump s a 0) 80)]) fun b _ ih s a =>
    (s, Nat.shiftLeft (packJump s a b.2) 80) :: ih (s + b.1) b.2
-- All step ends of table 4b, from rows and bands.
def ends (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (List.range 55).map (fun i => (i + 6, columnJumps R (i + 6))) ++ bandJumps weightBands 210 0
-- The list of step ends that the exact scan uses.
def exactEnds : List (ℕ × ℕ) := ends packedRows

-- Runs k more blocks of the exact scan for the divisor d and returns the new value.
def go (d k K v : ℕ) : ℕ :=
  forceL (fun R => forceL (fun E => force (1024 * K + 5) fun s => sweep E d k s v) (ends R)) packedRows

def go_eq (d k K v : ℕ) : go d k K v = sweep exactEnds d k (1024 * K + 5) v := by
  unfold go
  rw [forceL_eq, forceL_eq, force_eq, exactEnds]

/-! ### What the list `exactEnds` is: checked by the kernel -/

def okE : ℕ := forceL (fun R => forceL (fun E => cond (E.all fun e => Nat.blt 5 e.1 && tableDivisors.all fun g =>
  Nat.blt (tableEntry e.2 g % 2 ^ 40) (2 ^ 28) && Nat.blt (tableEntry e.2 g / 2 ^ 40) (2 ^ 28)) 1 0) (ends R)) packedRows
def okR : ℕ := forceL (fun R => cond ((List.range 55).all fun i => force (columnJumps R (i + 6)) fun T => tableDivisors.all fun g =>
  Nat.beq (tableEntry T g) (packJump (i + 6) (weightMillionths g (i + 5)) (weightMillionths g (i + 6))) &&
    (Nat.blt (weightMillionths g (i + 5)) (2 ^ 24) && Nat.blt (weightMillionths g (i + 6)) (2 ^ 24))) 1 0) packedRows
-- Checks that the bands put weight on divisor 1 only.
def bandCheck : ℕ := forceL (fun E => cond (E.all fun e => tableDivisors.all fun g =>
  Nat.beq g 1 || Nat.beq (tableEntry e.2 g) 0) 1 0) (bandJumps weightBands 210 0)

def okE_true : okE = 1 := by decide +kernel
def okR_true : okR = 1 := by decide +kernel
-- The band check succeeds.
def bandCheck_true : bandCheck = 1 := by decide +kernel
-- The list of step ends has fewer than 4096 entries.
def exactEnds_short : exactEnds.length < 2 ^ 12 := by decide +kernel
-- The bands lie below 2^20 in place and height.
def bands_small : 210 + (weightBands.map (·.1)).sum < 2 ^ 20 ∧ ∀ b ∈ weightBands, b.2 < 2 ^ 20 := by decide +kernel
def divs_mem : ∀ g < 421, g ∣ 420 → g ∈ tableDivisors := by decide +kernel

-- Every divisor of 420 is in the list of the table.
theorem mem_divs (g : ℕ) (hg : g ∣ 420) : g ∈ tableDivisors :=
  divs_mem g (lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hg) (by norm_num)) hg

-- A conditional that gives 1 tells that its test is true.
theorem of_cond (b : Bool) (h : cond b 1 0 = 1) : b = true := by cases b <;> simp_all

-- Every step end is at least 6 and has small packed entries.
theorem exactEnds_bounded (e : ℕ × ℕ) (he : e ∈ exactEnds) : 6 ≤ e.1 ∧ SmallEntry e := by
  have h := okE_true
  unfold okE at h
  rw [forceL_eq, forceL_eq] at h
  have h := List.all_eq_true.1 (of_cond _ h) e he
  rw [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  refine ⟨h.1, by omega, fun g hg => ?_⟩
  have h2 := h.2 g (mem_divs g hg)
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h2
  exact h2

theorem dl_jp (h T g a b : ℕ) (h0 : 0 < h) (hh : h < 2 ^ 20) (ha : a < 2 ^ 20 ∨ h < 2 ^ 16 ∧ a < 2 ^ 24)
    (hb : b < 2 ^ 20 ∨ h < 2 ^ 16 ∧ b < 2 ^ 24) (hf : tableEntry T g = packJump h a b) :
    stepWeight (h, T) g = ((b : ℚ) - a) / 10 ^ 6 := by
  have k1 : h * a < 2 ^ 40 := by rcases ha with ha | ⟨h1, ha⟩ <;> nlinarith
  have k2 : h * b < 2 ^ 40 := by rcases hb with hb | ⟨h1, hb⟩ <;> nlinarith
  have k3 : h * (b - a) ≤ h * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hv : val (h, T) g = (h : ℤ) * (b - a) := by
    unfold val
    rw [show tableEntry (h, T).2 g = tableEntry T g from rfl, hf]
    have e : packJump h a b = h * (b - a) + 2 ^ 40 * (h * (a - b)) := by
      unfold packJump
      rw [show Nat.shiftLeft (h * (a - b)) 40 = h * (a - b) * 2 ^ 40 from Nat.shiftLeft_eq _ _]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt (by omega), zero_add]
    rcases le_total a b with hab | hab
    · rw [Nat.sub_eq_zero_of_le hab]; push_cast [Nat.cast_sub hab]; ring
    · rw [Nat.sub_eq_zero_of_le hab]; push_cast [Nat.cast_sub hab]; ring
  have h0' : (h : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold stepWeight
  rw [hv]
  push_cast
  field_simp

-- The table has no weight below 6.
theorem weight_below_six (g s : ℕ) (hs : s < 6) : weightMillionths g s = 0 := by
  unfold weightMillionths
  rw [if_neg (by omega), if_neg (by omega)]

-- From 60 on only divisor 1 from 210 on has weight.
theorem weight_middle (g s : ℕ) (hs : 60 ≤ s) (h : g ≠ 1 ∨ s < 210) : weightMillionths g s = 0 := by
  unfold weightMillionths
  rw [if_neg (by omega), if_neg (by omega)]

-- The step weights of one row add up to its weight at the point.
theorem row_sum (g : ℕ) (hg : g ∈ tableDivisors) (s n : ℕ) (hn : n ≤ 55) :
    ((List.range n).map fun i => if i + 6 ≤ s then stepWeight (i + 6, columnJumps packedRows (i + 6)) g else 0).sum =
      (weightMillionths g (min s (n + 5)) : ℚ) / 10 ^ 6 := by
  induction n with
  | zero => rw [weight_below_six g _ (by omega)]; simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), List.map_singleton, List.sum_singleton]
    by_cases h : n + 6 ≤ s
    · have h1 := okR_true
      unfold okR at h1
      rw [forceL_eq] at h1
      have h1 := List.all_eq_true.1 (of_cond _ h1) n (List.mem_range.2 (by omega))
      rw [force_eq] at h1
      have h1 := List.all_eq_true.1 h1 g hg
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.blt_eq] at h1
      rw [if_pos h, dl_jp (n + 6) _ g _ _ (by omega) (by omega) (Or.inr ⟨by omega, h1.2.1⟩) (Or.inr ⟨by omega, h1.2.2⟩) h1.1,
        show min s (n + 5) = n + 5 by omega, show min s (n + 1 + 5) = n + 6 by omega]
      ring
    · rw [if_neg h, show min s (n + 5) = s by omega, show min s (n + 1 + 5) = s by omega, add_zero]

theorem fld_one (J : ℕ) (hJ : J < 2 ^ 80) : tableEntry (Nat.shiftLeft J 80) 1 = J := by
  unfold tableEntry
  refine (Nat.and_two_pow_sub_one_eq_mod _ 80).trans ?_
  have e : Nat.shiftRight (Nat.shiftLeft J 80) (80 * 1) = J := by
    refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
    rw [show Nat.shiftLeft J 80 = J * 2 ^ 80 from Nat.shiftLeft_eq _ _, mul_one]
    exact Nat.mul_div_cancel _ (by positivity)
  rw [e, Nat.mod_eq_of_lt hJ]

-- The step weight of a band jump is the difference of the two band values.
theorem stepWeight_bandJumps (s a b : ℕ) (h0 : 0 < s) (hs : s < 2 ^ 20) (ha : a < 2 ^ 20) (hb : b < 2 ^ 20) :
    stepWeight (s, Nat.shiftLeft (packJump s a b) 80) 1 = ((b : ℚ) - a) / 10 ^ 6 := by
  refine dl_jp s _ 1 a b h0 hs (Or.inl ha) (Or.inl hb) (fld_one _ ?_)
  have k1 : s * (b - a) < 2 ^ 40 := by have := Nat.sub_le b a; nlinarith
  have k2 : s * (a - b) < 2 ^ 40 := by have := Nat.sub_le a b; nlinarith
  unfold packJump
  rw [show Nat.shiftLeft (s * (a - b)) 40 = s * (a - b) * 2 ^ 40 from Nat.shiftLeft_eq _ _]
  omega

theorem bst_sum (s : ℕ) : ∀ (l : List (ℕ × ℕ)) (p a : ℕ), 0 < p → p + (l.map (·.1)).sum < 2 ^ 20 →
    (∀ b ∈ l, b.2 < 2 ^ 20) → a < 2 ^ 20 →
    ((bandJumps l p a).map fun e => if e.1 ≤ s then stepWeight e 1 else 0).sum =
      if s < p then 0 else ((bandValue p l s : ℚ) - a) / 10 ^ 6 := by
  intro l
  induction l with
  | nil =>
    intro p a hp h1 _ ha
    have e : bandJumps [] p a = [(p, Nat.shiftLeft (packJump p a 0) 80)] := rfl
    rw [e, List.map_singleton, List.sum_singleton]
    by_cases h : s < p
    · rw [if_pos h, if_neg (by simpa using h)]
    · rw [if_neg h, if_pos (by simpa using h), stepWeight_bandJumps p a 0 hp (by simpa using h1) ha (by norm_num)]
      simp [bandValue]
  | cons b l ih =>
    intro p a hp h1 h2 ha
    obtain ⟨w, v⟩ := b
    have hv : v < 2 ^ 20 := h2 (w, v) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h1
    have e : bandJumps ((w, v) :: l) p a = (p, Nat.shiftLeft (packJump p a v) 80) :: bandJumps l (p + w) v := rfl
    rw [e, List.map_cons, List.sum_cons,
      ih (p + w) v (by omega) (by omega) (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) hv]
    by_cases h : s < p
    · rw [if_neg (show ¬ (p, Nat.shiftLeft (packJump p a v) 80).1 ≤ s from by simpa using h), if_pos (show s < p + w by omega), if_pos h, add_zero]
    · rw [if_neg h, if_pos (by simpa using h), stepWeight_bandJumps p a v hp (by omega) ha hv]
      by_cases h3 : s < p + w
      · simp [bandValue, h, h3]
      · simp only [bandValue, h, h3, if_false]; ring

theorem bst_off (g : ℕ) (hg : g ∈ tableDivisors) (h1 : g ≠ 1) (s : ℕ) :
    ((bandJumps weightBands 210 0).map fun e => if e.1 ≤ s then stepWeight e g else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have h := bandCheck_true
  unfold bandCheck at h
  rw [forceL_eq] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (of_cond _ h) e he) g hg
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have h := h.resolve_left h1
  simp [stepWeight, val, h]

theorem W_rep (g : ℕ) (hg : g ∣ 420) (s : ℕ) :
    tableWeight g s = (exactEnds.map fun e => if e.1 ≤ s then stepWeight e g else 0).sum := by
  have hm := mem_divs g hg
  have e : exactEnds = (List.range 55).map (fun i => (i + 6, columnJumps packedRows (i + 6))) ++ bandJumps weightBands 210 0 := rfl
  rw [e, List.map_append, List.sum_append, List.map_map]
  have hr := row_sum g hm s 55 le_rfl
  have e2 : ((List.range 55).map ((fun e : ℕ × ℕ => if e.1 ≤ s then stepWeight e g else 0) ∘ fun i => (i + 6, columnJumps packedRows (i + 6)))).sum
      = (weightMillionths g (min s 60) : ℚ) / 10 ^ 6 := hr
  rw [e2]
  have hW : tableWeight g s = (weightMillionths g s : ℚ) / 10 ^ 6 := by unfold tableWeight; norm_num
  rw [hW]
  by_cases h1 : g = 1
  · subst h1
    rw [bst_sum s weightBands 210 0 (by norm_num) bands_small.1 bands_small.2 (by norm_num)]
    by_cases h2 : s < 210
    · rw [if_pos h2, add_zero]
      rcases Nat.lt_or_ge s 60 with h3 | h3
      · rw [show min s 60 = s by omega]
      · rw [weight_middle 1 s h3 (Or.inr h2), weight_middle 1 _ (by omega) (Or.inr (by omega))]
    · rw [if_neg h2, weight_middle 1 (min s 60) (by omega) (Or.inr (by omega))]
      have : weightMillionths 1 s = bandValue 210 weightBands s := by
        unfold weightMillionths; rw [if_pos ⟨rfl, by omega⟩]
      rw [this]; simp
  · rw [bst_off g hm h1, add_zero]
    rcases Nat.lt_or_ge s 60 with h3 | h3
    · rw [show min s 60 = s by omega]
    · rw [weight_middle g s h3 (Or.inl h1), weight_middle g _ (by omega) (Or.inl h1)]

-- The weighted sum of table 4b equals the sum over the exact step ends.
theorem coverSum_table_eq (d t : ℕ) : coverSum 6 420 tableWeight d t = stepSum exactEnds d t := coverSum_eq_stepSum tableWeight exactEnds (fun e he => (exactEnds_bounded e he).1) W_rep d t

/-! ### The chain -/

-- Says that the exact scan has covered K blocks for the divisor d with running value v.
/-- `F_d ≥ 1` on `6, ..., 1024 K + 5`, with the running value `v` -/
def CoverRun (d K v : ℕ) : Prop := CoversUpTo exactEnds d (1024 * K + 5) v

-- The exact scan starts with no blocks.
theorem CoverRun.start (d : ℕ) : CoverRun d 0 0 := by
  refine ⟨fun t h1 h2 => by omega, ?_⟩
  rw [← coverSum_table_eq]
  simp [coverSum]

-- One checked link of the exact scan extends the covered range.
def CoverRun.go {d K v : ℕ} (h : CoverRun d K v) (k : ℕ) {v' : ℕ} (hc : (Nat.beq (go d k K v) v' && Nat.blt 0 v') = true := by decide +kernel) :
    CoverRun d (K + k) v' := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, go_eq] at hc
  have := sweep_covers exactEnds (fun e he => (exactEnds_bounded e he).2) exactEnds_short d k _ v h (by omega)
  unfold CoverRun
  rw [show 1024 * (K + k) + 5 = 1024 * K + 5 + 1024 * k by ring, ← hc.1]
  exact this

-- A covered range gives the lower bound 1 at every point in it.
theorem CoverRun.use {d K v : ℕ} (h : CoverRun d K v) (t : ℕ) (h6 : 6 ≤ t) (ht : t ≤ 1024 * K + 5) : 1 ≤ coverSum 6 420 tableWeight d t := by
  rw [coverSum_table_eq]; exact h.1 t h6 ht

end
end ExactScan
end

section -- MidScanFrame
-- The definitions and the step lemma of the scan of the middle range.

/-!
The exact scan of `F_1` with every rounding upwards. It gives upper bounds for `F_1(6n)` from `n = 298` on.
-/

namespace MidScan
open ExactScan
open GreedyCover (force force_eq)

-- How far above 1 the first weighted sum at 6n may be, in units of one ten-thousandth.
/-- How far above `1` the value `F_1(6n)` may be, in units of `10^(-4)`; one number for each of nine ranges of `n`. -/
def midExcess (n : ℕ) : ℕ :=
  if n < 515 then 34 else if n < 817 then 35 else if n < 1552 then 25 else if n < 3104 then 17
  else if n < 6208 then 18 else if n < 11795 then 19 else if n < 23590 then 10
  else if n < 47180 then 11 else 9

/-- the running value after the jump `J` at `N`: up rounded up, down rounded down -/
def stepUp (v N J : ℕ) : ℕ := v + (Nat.land J mask40 * scanScale + (N - 1)) / N - Nat.shiftRight J 40 * scanScale / N

/-- the test at `N`: when `N = 6n` with `n ≥ 298`, the value `v` is at most `1 + midExcess n / 10^4` -/
def fits (v N : ℕ) : Bool :=
  Nat.blt 0 (N % 6) || Nat.blt N 1788 || Nat.ble (v * 10000) (ONE * (10000 + midExcess (N / 6)))

/-- `w` steps from slot `i` of `X` on; `0` when a test fails -/
def run (s X : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ v => v) fun _ ih i v =>
    force (stepUp v (s + 1 + i) (Nat.land (Nat.shiftRight X (80 * i)) mask80)) fun v =>
      cond (fits v (s + 1 + i)) (force (i + 1) fun i => ih i v) 0

/-- `k` blocks of 1024 from `s + 1` on -/
def sweep (E : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ v => v) fun _ ih s v =>
    force (blockSlots 1 s 1024 E 0) fun X => force (run s X 1024 0 v) fun v =>
      cond (Nat.beq v 0) 0 (force (s + 1024) fun s => ih s v)

/-- 8 blocks after the block `K`; the value goes in and comes out in units of `10^(-6)`, rounded up -/
def scan (K m : ℕ) : ℕ :=
  forceL (fun R => forceL (fun E => force (1024 * K + 5) fun s => force (m * scanScale) fun v =>
    force (sweep E 8 s v) fun u => cond (Nat.beq u 0) 0 (u / scanScale + 1)) (ends R)) packedRows

/-- The bound holds up to `6n ≤ M`, and `v` is an upper bound for `F_1(M)` in the unit `1 / ONE`. -/
def Below (M v : ℕ) : Prop :=
  (∀ n, 298 ≤ n → 6 * n ≤ M → stepSum exactEnds 1 (6 * n) ≤ 1 + (midExcess n : ℚ) / 10 ^ 4) ∧ ONE * stepSum exactEnds 1 M ≤ (v : ℚ)

theorem step_below (M v p n : ℕ) (hj : jumpAt exactEnds 1 (M + 1) = (p : ℤ) - n) (hp : p < 2 ^ 40)
    (hv : Below M v) (h : fits (stepUp v (M + 1) (p + 2 ^ 40 * n)) (M + 1) = true) :
    Below (M + 1) (stepUp v (M + 1) (p + 2 ^ 40 * n)) := by
  have e1 : Nat.land (p + 2 ^ 40 * n) mask40 = p := by
    refine (Nat.and_two_pow_sub_one_eq_mod _ 40).trans ?_
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have e2 : Nat.shiftRight (p + 2 ^ 40 * n) 40 = n := by
    refine (Nat.shiftRight_eq_div_pow _ 40).trans ?_
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hp, zero_add]
  unfold stepUp at h ⊢
  rw [e1, e2] at h ⊢
  have hN : (0 : ℚ) < ((M + 1 : ℕ) : ℚ) := by positivity
  have a1 : (p : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) ≤ (((p * scanScale + (M + 1 - 1)) / (M + 1) : ℕ) : ℚ) := by
    rw [div_le_iff₀ hN]
    have h1 := Nat.div_add_mod (p * scanScale + (M + 1 - 1)) (M + 1)
    have h2 := Nat.mod_lt (p * scanScale + (M + 1 - 1)) (by omega : 0 < M + 1)
    have h3 : p * scanScale ≤ (M + 1) * ((p * scanScale + (M + 1 - 1)) / (M + 1)) := by omega
    exact_mod_cast h3.trans (Nat.le_of_eq (Nat.mul_comm _ _))
  have a2 : ((n * scanScale / (M + 1) : ℕ) : ℚ) ≤ (n : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) := by
    rw [le_div_iff₀ hN]; exact_mod_cast Nat.div_mul_le_self _ _
  generalize (p * scanScale + (M + 1 - 1)) / (M + 1) = a at *
  generalize n * scanScale / (M + 1) = b at *
  have key : ONE * stepSum exactEnds 1 (M + 1) ≤ ((v + a - b : ℕ) : ℚ) := by
    have h1 : (v : ℚ) + a ≤ ((v + a - b : ℕ) : ℚ) + b := by
      exact_mod_cast (show v + a ≤ v + a - b + b by omega)
    rw [stepSum_succ, hj, mul_add]
    have e3 : (ONE : ℚ) * (((p : ℤ) - n : ℤ) / (10 ^ 6 * ((M + 1 : ℕ) : ℚ))) =
        (p : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) - (n : ℚ) * scanScale / ((M + 1 : ℕ) : ℚ) := by
      have : (ONE : ℚ) = scanScale * 10 ^ 6 := by norm_num [ONE, scanScale]
      rw [this]
      push_cast
      field_simp
    rw [e3]
    linarith [hv.2]
  refine ⟨fun m hm ht => ?_, key⟩
  rcases Nat.lt_or_ge M (6 * m) with hlt | hle
  · have e : M + 1 = 6 * m := by omega
    unfold fits at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.ble_eq, e,
      Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num)] at h
    have h : (v + a - b) * 10000 ≤ ONE * (10000 + midExcess m) := by
      rcases h with (h | h) | h
      · omega
      · omega
      · exact h
    rw [e] at key
    have h' : ((v + a - b : ℕ) : ℚ) * 10000 ≤ ONE * (10000 + midExcess m) := by exact_mod_cast h
    have h0 : (0 : ℚ) < ONE := by exact_mod_cast (by decide : 0 < ONE)
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  · exact hv.1 m hm hle

theorem run_below (s X : ℕ) (hX : X = ∑ p ∈ Finset.range 1024, slot exactEnds 1 (s + 1 + p) * 2 ^ (80 * p)) :
    ∀ k i v, i + k ≤ 1024 → Below (s + i) v → run s X k i v ≠ 0 → Below (s + i + k) (run s X k i v) := by
  have hE : ∀ e ∈ exactEnds, SmallEntry e := fun e he => (exactEnds_bounded e he).2
  have hlt : ∀ N, slot exactEnds 1 N < 2 ^ 80 := by
    intro N
    obtain ⟨p, n, h1, -, h3, h4⟩ := slot_eq_up_down 1 N exactEnds hE
    have := exactEnds_short
    rw [h1]; omega
  intro k
  induction k with
  | zero => intro i v _ h _; exact h
  | succ k ih =>
    intro i v hi h hr
    have e : run s X (k + 1) i v = force (stepUp v (s + 1 + i) (Nat.land (Nat.shiftRight X (80 * i)) mask80)) fun v =>
        cond (fits v (s + 1 + i)) (force (i + 1) fun i => run s X k i v) 0 := rfl
    have hs : Nat.land (Nat.shiftRight X (80 * i)) mask80 = slot exactEnds 1 (s + 1 + i) := by
      refine (Nat.and_two_pow_sub_one_eq_mod _ 80).trans ?_
      have : Nat.shiftRight X (80 * i) = X / 2 ^ (80 * i) := Nat.shiftRight_eq_div_pow _ _
      rw [this, hX]
      simp only [pow_mul]
      exact digit _ 1024 (fun p => slot exactEnds 1 (s + 1 + p)) (fun p => hlt _) i (by omega)
    obtain ⟨p, n, h1, h2, h3, -⟩ := slot_eq_up_down 1 (s + 1 + i) exactEnds hE
    have := exactEnds_short
    rw [e, force_eq, force_eq, hs, h1, show s + 1 + i = s + i + 1 by ring] at hr ⊢
    rw [show s + 1 + i = s + i + 1 by ring] at h2
    cases hb : fits (stepUp v (s + i + 1) (p + 2 ^ 40 * n)) (s + i + 1) with
    | false => rw [hb] at hr; exact absurd rfl hr
    | true =>
      rw [hb] at hr
      have := step_below (s + i) v p n h2 (by omega) h hb
      have := ih (i + 1) _ (by omega) this hr
      rw [show s + i + (k + 1) = s + (i + 1) + k by ring]
      exact this

theorem sweep_below : ∀ k s v, Below s v → sweep exactEnds k s v ≠ 0 → Below (s + 1024 * k) (sweep exactEnds k s v) := by
  intro k
  induction k with
  | zero => intro s v h _; exact h
  | succ k ih =>
    intro s v h hr
    have e : sweep exactEnds (k + 1) s v = force (blockSlots 1 s 1024 exactEnds 0) fun X => force (run s X 1024 0 v) fun v =>
        cond (Nat.beq v 0) 0 (force (s + 1024) fun s => sweep exactEnds k s v) := rfl
    have hX := blockSlots_eq 1 s 1024 exactEnds 0 fun e he => (exactEnds_bounded e he).2
    rw [zero_add] at hX
    have hrun := run_below s _ hX 1024 0 v (by norm_num) h
    rw [e, force_eq, force_eq] at hr ⊢
    generalize run s (blockSlots 1 s 1024 exactEnds 0) 1024 0 v = u at hr hrun ⊢
    cases hb : Nat.beq u 0 with
    | true => rw [hb] at hr; exact absurd rfl hr
    | false =>
      rw [hb, force_eq] at hr
      rw [force_eq]
      have hu : u ≠ 0 := by rintro rfl; exact absurd hb (by decide)
      rw [show s + 1024 * (k + 1) = s + 1024 + 1024 * k by ring]
      exact ih _ _ (hrun hu) hr

-- Says that the excess bound holds up to block K and gives a bound for the sum at its end.
/-- The bound holds up to the block `K`, and `F_1` at its end is at most `m / 10^6`. -/
def Upto (K m : ℕ) : Prop := Below (1024 * K + 5) (m * scanScale)

-- The chain of the middle scan starts with no blocks.
/-- the chain starts with no blocks and the value `0` -/
theorem Upto.start : Upto 0 0 := by
  refine ⟨fun n h1 h2 => by omega, ?_⟩
  rw [← coverSum_table_eq]
  simp [coverSum]

-- One link of the middle scan extends the bound by 8 blocks.
/-- one link of the chain: 8 more blocks -/
theorem Upto.go {K m : ℕ} (h : Upto K m) {m' : ℕ}
    (hc : (Nat.beq (scan K m) m' && Nat.blt 0 m') = true := by decide +kernel) : Upto (K + 8) m' := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
  unfold scan at hc
  rw [forceL_eq, forceL_eq, force_eq, force_eq, force_eq] at hc
  have e : ends packedRows = exactEnds := rfl
  rw [e] at hc
  obtain ⟨h1, h2⟩ := hc
  cases hb : Nat.beq (sweep exactEnds 8 (1024 * K + 5) (m * scanScale)) 0 with
  | true => rw [hb] at h1; exact absurd h2 (h1 ▸ lt_irrefl 0)
  | false =>
    rw [hb, Bool.cond_false] at h1
    have hu : sweep exactEnds 8 (1024 * K + 5) (m * scanScale) ≠ 0 := by
      intro h0; rw [h0] at hb; exact absurd hb (by decide)
    have H := sweep_below 8 _ _ h hu
    unfold Upto
    rw [show 1024 * (K + 8) + 5 = 1024 * K + 5 + 1024 * 8 by ring]
    refine ⟨H.1, H.2.trans ?_⟩
    rw [← h1]
    exact_mod_cast (Nat.lt_div_mul_add (show 0 < scanScale by decide)).le.trans_eq (Nat.succ_mul _ _).symm

end MidScan
end

section -- JointScanProgram
-- The joint scan of F_1: groups of 96 numbers tested at once with packed lanes (program only; soundness in JointScanProof).

/-
Lane layout: 80 bits a number; 10 bits of precision in the reciprocals a1 = floor(2^50 / (s + 96)) and
a2 = ceil(2^50 / (s + 1)); guard bit 79. A group starts at s + 1 with s % 96 = 5. It tests in every lane the lower
bound 1 and, from s = 540005 on, the cap 1.0013; below that it tests the middle bound at the multiples of 6.
-/

namespace JointScan
open ExactScan
open GreedyCover (force force_eq)

noncomputable section

/-- `w` lanes of `d` bits, each holding 1 -/
def lanes (d w : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => Nat.shiftLeft r d + 1) w

/-- a one in every lane of a group -/
def ones : ℕ := lanes 80 96
/-- the number that frees the lanes which are not at a multiple of 6 (the other lanes of a group are 16 of 480 bits) -/
def free : ℕ := Nat.shiftLeft (ones - lanes 480 16) 77

/-- the least allowed excess of the middle bound among the 16 points `n, ..., n + 15` of a group -/
def least (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (MidScan.midExcess n) (fun i r => Nat.min r (MidScan.midExcess (n + i + 1))) 15

/-- One group of 96 numbers `s+1 .. s+96`, slots in `X` (80-bit lanes, up part in the low 40 bits), `O` is a one in every
lane and `E6` frees the lanes that are not at a multiple of 6. Tests both bounds in every lane and passes the new lower
and upper carried value to `c`; `0` when a test fails. -/
def grp (O E6 s X v u : ℕ) (c : ℕ → ℕ → ℕ) : ℕ :=
  force (Nat.land X (mask40 * O)) fun Sp => force (Nat.land (Nat.shiftRight X 40) (mask40 * O)) fun Sq =>
  force (Nat.land (O * Sp) (mask80 * O)) fun Pp => force (Nat.land (O * Sq) (mask80 * O)) fun Qp =>
  force (scanScale * 1024 / (s + 96)) fun a1 => force ((scanScale * 1024 + s) / (s + 1)) fun a2 =>
  force (Nat.shiftLeft O 79) fun G =>
  force (Nat.land (G + (Pp * a1 + O * (v * 1024)) - (Qp * a2 + O * (ONE * 1024))) G) fun zl =>
  force (cond (Nat.blt s 540005) E6 0) fun mk =>
  force (cond (Nat.blt s 540005)
    (ONE / 10000 * (10000 + least ((s + 1) / 6)))
    (ONE / 10000 * 10013)) fun T =>
  force (Nat.land (G + (Qp * a1 + O * (T * 1024) + mk) - (Pp * a2 + O * (u * 1024))) G) fun zu =>
  force (Nat.land (Nat.shiftRight Pp 7600) mask80) fun SP => force (Nat.land (Nat.shiftRight Qp 7600) mask80) fun SQ =>
  force (Nat.land (Nat.shiftRight (O * Pp) 7600) mask80) fun TP => force (Nat.land (Nat.shiftRight (O * Qp) 7600) mask80) fun TQ =>
  force (96 * SP - TP) fun MP => force (96 * SQ - TQ) fun MQ =>
  force ((s + 1) * (s + 1)) fun B2 => force (B2 * (s + 1)) fun B3 =>
  force (v + scanScale * (SP * B2 - MP * (s + 1)) / B3 -
    (scanScale * (SQ * B2 - MQ * (s + 1) + 95 * MQ) + B3 - 1) / B3) fun v' =>
  force (u + (scanScale * (SP * B2 - MP * (s + 1) + 95 * MP) + B3 - 1) / B3 -
    scanScale * (SQ * B2 - MQ * (s + 1)) / B3) fun u' =>
  cond (Nat.beq zl G && Nat.beq zu G && Nat.ble ONE v' && Nat.blt (v' + u') 18446744073709551616) (c v' u') 0

/-- `k` groups of 96 from `s + 1` on, slots in `X` -/
def groups (O E6 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ _ v u c => c v u) fun _ ih s X v u c =>
    force (Nat.land X (mask80 * O)) fun x => grp O E6 s x v u fun v u =>
      force (s + 96) fun s => force (Nat.shiftRight X 7680) fun X => ih s X v u c

/-- `k` blocks of 1536 (16 groups) from `s + 1` on -/
def sweepJ (E : List (ℕ × ℕ)) (O E6 : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ v u c => c v u) fun _ ih s v u c =>
    force (FastSlots.fastSlots 1 s 1536 E 0) fun X => groups O E6 16 s X v u fun v u => force (s + 1536) fun s => ih s v u c

/-- `k` blocks of 1536 from `s + 1` on with the carried values `v`, `u`: `1` when every test passes and the values at
the end are `v'`, `u'` -/
def goJ (k s v u v' u' : ℕ) : ℕ :=
  forceL (fun R => forceL (fun E => force ones fun O => force free fun E6 =>
    force s fun s => sweepJ E O E6 k s v u fun a b => cond (Nat.beq a v' && Nat.beq b u') 1 0) (ends R)) packedRows

end
end JointScan
end

section -- FastBlockSlotsProof
-- The fast slots are equal to blockSlots for all arguments, so rows, bands and every block start are covered.

namespace FastSlots
open ExactScan
open GreedyCover (force_eq)

/-- One step end: the fast loop gives the same number as `ev`. -/
theorem fastEv_eq (d s w : ℕ) (e : ℕ × ℕ) (r : ℕ) : fastEv d s w e r = ev d s w e r := by
  unfold fastEv ev
  simp only [force_eq]
  rfl

/-- The fast slots equal the old slots, so a scan may use either one. -/
theorem fastSlots_eq (d s w : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) : fastSlots d s w E r = blockSlots d s w E r := by
  induction E generalizing r with
  | nil => rfl
  | cons e E ih =>
    show GreedyCover.force (fastEv d s w e r) (fastSlots d s w E) =
      GreedyCover.force (ev d s w e r) (blockSlots d s w E)
    rw [force_eq, force_eq, fastEv_eq, ih]

end FastSlots
end

section -- JointScanProof
-- Soundness of the joint scan of F_1: a checked link extends the range of the three bounds.
/- The slots are `FastSlots.fastSlots`, which equals `ExactScan.blockSlots` (`fastSlots_eq`).
`groups_sound` takes any number `X` that holds the slots of its points. -/

namespace JointScan
open Finset ExactScan
open GreedyCover (force force_eq)

noncomputable section

/-- the number with the lanes `f 0, f 1, ...` of 80 bits -/
def packed (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, f j * (2 ^ 80) ^ j

/-- the sum of two packed numbers, lane by lane -/
theorem packed_add (f g : ℕ → ℕ) (n : ℕ) : packed f n + packed g n = packed (fun k => f k + g k) n := by
  simp only [packed, add_mul, sum_add_distrib]

/-- a factor goes into every lane -/
theorem packed_mul (f : ℕ → ℕ) (a n : ℕ) : a * packed f n = packed (fun k => a * f k) n := by
  simp only [packed, mul_sum, mul_assoc]

/-- the lowest lane and the rest -/
theorem packed_succ (f : ℕ → ℕ) (n : ℕ) : packed f (n + 1) = f 0 + 2 ^ 80 * packed (fun j => f (j + 1)) n := by
  rw [packed_mul]
  unfold packed
  rw [sum_range_succ', add_comm, pow_zero, mul_one]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [pow_succ]; ring)

/-- small lanes give a small number -/
theorem packed_lt (f : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, f j < 2 ^ 80) : packed f n < (2 ^ 80) ^ n := by
  induction n generalizing f with
  | zero => simp [packed]
  | succ n ih =>
    have := ih (fun j => f (j + 1)) fun j hj => h _ (by omega)
    have := h 0 (by omega)
    rw [packed_succ, pow_succ' (2 ^ 80 : ℕ)]
    refine lt_of_lt_of_le (?_ : _ < 2 ^ 80 * (packed (fun j => f (j + 1)) n + 1)) (Nat.mul_le_mul_left _ ‹_›)
    omega

/-- one lane is read back -/
theorem lane (f : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, f j < 2 ^ 80) (j : ℕ) (hj : j < n) :
    packed f n / (2 ^ 80) ^ j % 2 ^ 80 = f j := by
  have e : packed f n = ∑ p ∈ range n, (if p < n then f p else 0) * (2 ^ 80) ^ p :=
    sum_congr rfl fun p hp => by simp [mem_range.1 hp]
  rw [e, digit _ n (fun p => if p < n then f p else 0) (fun p => by
    split_ifs with c
    exacts [h p c, by positivity]) j hj, if_pos hj]

/-- `and` works on two digits separately -/
theorem land_split (k a b c d : ℕ) (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + 2 ^ k * b) &&& (c + 2 ^ k * d) = (a &&& c) + 2 ^ k * (b &&& d) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, add_comm a, add_comm c, add_comm (a &&& c), Nat.testBit_two_pow_mul_add b ha,
    Nat.testBit_two_pow_mul_add d hc, Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split_ifs <;> simp

/-- `and` works lane by lane -/
theorem lane_and (f g : ℕ → ℕ) (n : ℕ) (hf : ∀ j < n, f j < 2 ^ 80) (hg : ∀ j < n, g j < 2 ^ 80) :
    packed f n &&& packed g n = packed (fun j => f j &&& g j) n := by
  induction n generalizing f g with
  | zero => simp [packed]
  | succ n ih =>
    rw [packed_succ, packed_succ, packed_succ, land_split 80 _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega)),
      ih _ _ (fun j hj => hf _ (by omega)) (fun j hj => hg _ (by omega))]

/-- the guard bits of a difference tell that every lane passes -/
theorem guard_lanes (x y : ℕ → ℕ) (n : ℕ) (hx : ∀ j < n, x j < 2 ^ 79) (hy : ∀ j < n, y j ≤ 2 ^ 79)
    (h : Nat.land (packed (fun k => 2 ^ 79 + x k) n - packed y n) (packed (fun _ => 2 ^ 79) n) =
      packed (fun _ => 2 ^ 79) n) : ∀ j < n, y j ≤ x j := by
  intro j hj
  have hz : ∀ i < n, 2 ^ 79 + x i - y i < 2 ^ 80 := fun i hi => by have := hx i hi; omega
  have e : packed (fun k => 2 ^ 79 + x k) n - packed y n = packed (fun i => 2 ^ 79 + x i - y i) n := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [packed_add]
    refine sum_congr rfl fun i hi => ?_
    have := hy i (mem_range.1 hi)
    beta_reduce
    rw [Nat.sub_add_cancel (by omega)]
  rw [e] at h
  replace h : packed (fun i => 2 ^ 79 + x i - y i) n &&& packed (fun _ => 2 ^ 79) n = packed (fun _ => 2 ^ 79) n := h
  rw [lane_and _ _ n hz (fun _ _ => by norm_num)] at h
  have h := congrArg (fun t => t / (2 ^ 80) ^ j % 2 ^ 80) h
  rw [lane _ n (fun i hi => Nat.and_le_left.trans_lt (hz i hi)) j hj, lane _ n (fun _ _ => by norm_num) j hj] at h
  have := h.symm.le.trans Nat.and_le_left
  omega

/-- multiplying by ones in every lane gives the sums of the first lanes -/
theorem prefix_sums (f : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, ∑ j ∈ range (k + 1), f j < 2 ^ 80) :
    packed (fun _ => 1) n * packed f n % (2 ^ 80) ^ n = packed (fun k => ∑ j ∈ range (k + 1), f j) n := by
  rw [← Nat.mod_eq_of_lt (packed_lt _ n h), ← ZMod.val_natCast, ← ZMod.val_natCast]
  refine congrArg _ ?_
  simp only [packed, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, one_mul]
  have z : (2 ^ 80 : ZMod ((2 ^ 80) ^ n)) ^ n = 0 := by exact_mod_cast ZMod.natCast_self ((2 ^ 80) ^ n)
  have e : ∀ x : ZMod ((2 ^ 80) ^ n), ∀ m, (∑ k ∈ range m, (∑ j ∈ range (k + 1), (f j : ZMod ((2 ^ 80) ^ n))) * x ^ k) * (1 - x) =
      ∑ j ∈ range m, f j * x ^ j - (∑ j ∈ range m, (f j : ZMod ((2 ^ 80) ^ n))) * x ^ m := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => simp only [sum_range_succ _ m, add_mul, ih]; ring
  have g := geom_sum_mul_neg (2 ^ 80 : ZMod ((2 ^ 80) ^ n)) n
  have e := e (2 ^ 80) n
  rw [z, sub_zero] at g
  rw [z, mul_zero, sub_zero] at e
  rw [← e, mul_left_comm, g, mul_one]

/-- the constants of the program as lanes -/
def ones_lanes : ones = packed (fun _ => 1) 96 := by unfold packed; decide +kernel
/-- the lanes that the middle bound leaves free -/
def free_lanes : free = packed (fun k => if 6 ∣ k then 0 else 2 ^ 77) 96 := by unfold packed; decide +kernel
/-- the mask of all lanes is the remainder -/
def low_lanes (x : ℕ) : Nat.land x (mask80 * ones) = x % (2 ^ 80) ^ 96 := by
  have key : ∀ a b, mask80 * ones + 1 = Nat.shiftLeft 1 (a * b) → Nat.land x (mask80 * ones) = x % (2 ^ a) ^ b := by
    intro a b h
    rw [← pow_mul, show mask80 * ones = 2 ^ (a * b) - 1 from
      Nat.eq_sub_of_add_eq (h.trans ((Nat.shiftLeft_eq _ _).trans (one_mul _)))]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  exact key 80 96 (by decide +kernel)

/-- the list of step ends is short enough for the lanes -/
def ends_count : exactEnds.length ≤ 1200 := by decide +kernel

/-- the jumps at each point, split into up and down -/
theorem jumps (N : ℕ) : ∃ p q : ℕ, slot exactEnds 1 N = p + 2 ^ 40 * q ∧ jumpAt exactEnds 1 N = (p : ℤ) - q ∧
    p ≤ 2 ^ 28 * 1200 ∧ q ≤ 2 ^ 28 * 1200 := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := slot_eq_up_down 1 N exactEnds fun e he => (exactEnds_bounded e he).2
  exact ⟨p, q, h1, h2, h3.trans (Nat.mul_le_mul_left _ ends_count), h4.trans (Nat.mul_le_mul_left _ ends_count)⟩

/-- bounds for the sums of the first lanes and for the three lanes that the program reads -/
theorem sums (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 2 ^ 28 * 1200) : (∀ k < 96, ∑ j ∈ range (k + 1), f j ≤ 2 ^ 45) ∧
    Nat.land (ones * packed f 96) (mask80 * ones) = packed (fun k => ∑ j ∈ range (k + 1), f j) 96 ∧
    Nat.land (Nat.shiftRight (ones * packed (fun k => ∑ j ∈ range (k + 1), f j) 96) 7600) mask80 =
      ∑ k ∈ range 96, ∑ j ∈ range (k + 1), f j ∧
    Nat.land (Nat.shiftRight (packed (fun k => ∑ j ∈ range (k + 1), f j) 96) 7600) mask80 = ∑ j ∈ range 96, f j := by
  have h1 : ∀ k < 96, ∑ j ∈ range (k + 1), f j ≤ 2 ^ 45 := by
    intro k hk
    refine (sum_le_card_nsmul (range (k + 1)) f _ fun j _ => hf j).trans ?_
    rw [card_range, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (show k + 1 ≤ 96 by omega)).trans (by norm_num)
  have top : ∀ g : ℕ → ℕ, ∑ j ∈ range 96, g j < 2 ^ 80 →
      Nat.land (Nat.shiftRight (ones * packed g 96) 7600) mask80 = ∑ j ∈ range 96, g j ∧
      Nat.land (Nat.shiftRight (packed (fun k => ∑ j ∈ range (k + 1), g j) 96) 7600) mask80 = ∑ j ∈ range 96, g j := by
    intro g h
    have hk : ∀ k < 96, ∑ j ∈ range (k + 1), g j < 2 ^ 80 := fun k hk =>
      (sum_le_sum_of_subset (range_subset_range.2 (by omega))).trans_lt h
    have top : ∀ x, Nat.land (Nat.shiftRight x 7600) mask80 = x % (2 ^ 80) ^ 96 / (2 ^ 80) ^ 95 % 2 ^ 80 := by
      intro x
      rw [pow_succ _ 95, Nat.mod_mul_right_div_self, Nat.mod_mod, ← pow_mul]
      refine (Nat.and_two_pow_sub_one_eq_mod _ 80).trans (congrArg (· % 2 ^ 80) ?_)
      exact Nat.shiftRight_eq_div_pow _ _
    rw [top, top, ones_lanes, prefix_sums g 96 hk, Nat.mod_eq_of_lt (packed_lt _ 96 hk), lane _ 96 hk 95 (by omega)]
    exact ⟨rfl, rfl⟩
  refine ⟨h1, ?_, (top _ ?_).1, (top f ((h1 95 (by omega)).trans_lt (by norm_num))).2⟩
  · rw [low_lanes, ones_lanes, prefix_sums f 96 fun k hk => (h1 k hk).trans_lt (by norm_num)]
  · refine (sum_le_card_nsmul _ _ _ fun k hk => h1 k (mem_range.1 hk)).trans_lt ?_
    rw [card_range]; norm_num

/-- rounding a quotient up does not go below it -/
theorem ceil_ge (a b : ℕ) (hb : 0 < b) : (a : ℚ) / b ≤ (((a + b - 1) / b : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a + b - 1) hb
  exact_mod_cast (show a ≤ (a + b - 1) / b * b by omega)

/-- the sum of `p j / (B + j)` between its two tangent bounds, as used for the carried values -/
theorem tangent_sum (p : ℕ → ℕ) (B : ℚ) (hB : 0 < B) :
    ((∑ j ∈ range 96, (p j : ℚ)) * B ^ 2 - (∑ j ∈ range 96, (j : ℚ) * p j) * B) / B ^ 3 ≤ ∑ j ∈ range 96, (p j : ℚ) / (B + j) ∧
    ∑ j ∈ range 96, (p j : ℚ) / (B + j) ≤ ((∑ j ∈ range 96, (p j : ℚ)) * B ^ 2 - (∑ j ∈ range 96, (j : ℚ) * p j) * B +
      95 * ∑ j ∈ range 96, (j : ℚ) * p j) / B ^ 3 := by
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
  constructor <;> refine sum_le_sum fun j hj => ?_ <;> have h : 0 < B + j := by positivity
  · rw [div_le_div_iff₀ (by positivity) h]
    have : 0 ≤ (p j : ℚ) * B * j ^ 2 := by positivity
    linear_combination this
  · rw [div_le_div_iff₀ h (by positivity)]
    have : (j : ℚ) ≤ 95 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hj)
    have : 0 ≤ (p j : ℚ) * j * ((95 - j) * (B + j) + j ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) h.le) (by positivity))
    linear_combination this

/-- The joint scan is done up to `T` with a lower value `v` and an upper value `u` for `ONE * F_1(T)`: `F_1 ≥ 1` on `6..T`,
the middle bound at `6n ≤ T`, `6n ≤ 540000`, `n ≥ 298`, and `F_1 ≤ 1.0013` on `540006..T`. -/
def JointRun (T v u : ℕ) : Prop :=
  CoversUpTo exactEnds 1 T v ∧
  (∀ n, 298 ≤ n → 6 * n ≤ T → 6 * n ≤ 540000 → stepSum exactEnds 1 (6 * n) ≤ 1 + (MidScan.midExcess n : ℚ) / 10 ^ 4) ∧
  (∀ t, 540006 ≤ t → t ≤ T → stepSum exactEnds 1 t ≤ 10013 / 10000) ∧ ONE * stepSum exactEnds 1 T ≤ (u : ℚ)

/-- the chain starts where the exact scan and the middle scan have arrived -/
theorem JointRun.of {K v m : ℕ} (h : CoverRun 1 K v) (h' : MidScan.Upto K m) (hK : 1024 * K + 5 < 540006 := by decide) :
    JointRun (1024 * K + 5) v (m * scanScale) :=
  ⟨h, fun n h1 h2 _ => h'.1 n h1 h2, fun t h1 h2 => by omega, h'.2⟩

/-- the least excess of a group is at most the one at each of its points -/
theorem least_le (n i : ℕ) (h : i ≤ 15) : least n ≤ MidScan.midExcess (n + i) := by
  unfold least
  generalize 15 = w at h ⊢
  induction w with
  | zero => rw [Nat.le_zero.1 h]; exact le_rfl
  | succ w ih =>
    rcases h.lt_or_eq with c | rfl
    exacts [(Nat.min_le_left _ _).trans (ih (by omega)), Nat.min_le_right _ _]

/-- a passed lane test as an inequality of fractions with the two ends `A`, `B` of the group -/
theorem lane_test {x y a b c d : ℕ} {A B : ℚ} (h : x * a + c * 1024 ≤ y * b + d * 1024)
    (ha : (scanScale : ℚ) * 1024 / B ≤ a) (hb : (b : ℚ) ≤ scanScale * 1024 / A) :
    (c : ℚ) + scanScale * (x / B) ≤ d + scanScale * (y / A) := by
  have t : (x : ℚ) * a + c * 1024 ≤ y * b + d * 1024 := by exact_mod_cast h
  have t1 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) x)
  have t2 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℚ) y)
  linear_combination (t + t1 + t2) / 1024

set_option maxHeartbeats 1000000 in
/-- one group of 96 numbers: when its test passes, the range grows by 96 -/
theorem grp_sound {s v u : ℕ} (h : JointRun s v u) (hs : 2 ^ 17 ≤ s) (h5 : s % 96 = 5) (hv : v + u < 2 ^ 64)
    (c : ℕ → ℕ → ℕ) (hr : grp ones free s (packed (fun k => slot exactEnds 1 (s + 1 + k)) 96) v u c ≠ 0) :
    ∃ v' u', grp ones free s (packed (fun k => slot exactEnds 1 (s + 1 + k)) 96) v u c = c v' u' ∧
      JointRun (s + 96) v' u' ∧ v' + u' < 2 ^ 64 := by
  choose p q hslot hjump hp hq using fun k => jumps (s + 1 + k)
  have hp40 : ∀ k, p k < 2 ^ 40 := fun k => (hp k).trans_lt (by norm_num)
  have hq40 : ∀ k, q k < 2 ^ 40 := fun k => (hq k).trans_lt (by norm_num)
  obtain ⟨hP, tp1, tp2, tp3⟩ := sums p hp
  obtain ⟨hQ, tq1, tq2, tq3⟩ := sums q hq
  have eO : ∀ a, ones * a = packed (fun _ => a) 96 := fun a => by
    rw [mul_comm, ones_lanes, packed_mul]; simp only [mul_one]
  have emul : ∀ (f : ℕ → ℕ) a, packed f 96 * a = packed (fun k => f k * a) 96 := fun f a => by
    rw [mul_comm, packed_mul]; simp only [mul_comm]
  have hx : ∀ k, slot exactEnds 1 (s + 1 + k) < 2 ^ 80 := fun k => by
    have := hp40 k; have := hq40 k; have := hslot k; omega
  have eSp : Nat.land (packed (fun k => slot exactEnds 1 (s + 1 + k)) 96) (mask40 * ones) = packed p 96 := by
    rw [mul_comm, eO]
    refine (lane_and _ _ 96 (fun k _ => hx k) fun _ _ => by decide).trans (sum_congr rfl fun k _ => ?_)
    refine congrArg (· * _) ((Nat.and_two_pow_sub_one_eq_mod _ 40).trans ?_)
    have := hp40 k
    have := hslot k
    omega
  have eSq : Nat.land (Nat.shiftRight (packed (fun k => slot exactEnds 1 (s + 1 + k)) 96) 40) (mask40 * ones) = packed q 96 := by
    have e : (packed (fun k => slot exactEnds 1 (s + 1 + k)) 96 &&& packed (fun _ => 2 ^ 40 * mask40) 96) >>> 40 = packed q 96 := by
      have e : packed (fun k => slot exactEnds 1 (s + 1 + k)) 96 &&& packed (fun _ => 2 ^ 40 * mask40) 96 = 2 ^ 40 * packed q 96 := by
        rw [lane_and _ _ 96 (fun k _ => hx k) fun _ _ => by decide, packed_mul]
        refine sum_congr rfl fun k _ => congrArg (· * _) ?_
        beta_reduce
        have e := land_split 40 (p k) (q k) 0 mask40 (hp40 k) (by norm_num)
        rw [zero_add, Nat.and_zero, zero_add] at e
        rw [hslot, e]
        exact congrArg _ ((Nat.and_two_pow_sub_one_eq_mod _ 40).trans (Nat.mod_eq_of_lt (hq40 k)))
      rw [e, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
    rw [← e, Nat.shiftRight_and_distrib, mul_comm, eO, show packed (fun _ => 2 ^ 40 * mask40) 96 = packed (fun _ => mask40) 96 <<< 40 by
      rw [Nat.shiftLeft_eq, emul]; simp only [mul_comm], Nat.shiftLeft_shiftRight]
    rfl
  have eG : Nat.shiftLeft ones 79 = packed (fun _ => 2 ^ 79) 96 := by
    rw [← eO]; exact Nat.shiftLeft_eq _ _
  obtain ⟨e, emk, he, hmid, hhigh⟩ : ∃ e : ℕ → ℕ, cond (Nat.blt s 540005) free 0 = packed e 96 ∧ (∀ k, e k ≤ 2 ^ 77) ∧
      (∀ k, 6 ∣ k → e k = 0) ∧ (540005 ≤ s → ∀ k, e k = 0) := by
    cases hb : Nat.blt s 540005 with
    | false => exact ⟨fun _ => 0, by simp [packed], fun _ => by positivity, fun _ _ => rfl, fun _ _ => rfl⟩
    | true =>
      rw [Nat.blt_eq] at hb
      refine ⟨_, free_lanes, fun k => ?_, fun k hk => if_pos hk, fun h => by omega⟩
      split_ifs <;> norm_num
  have hT : ∀ n, ONE / 10000 * (10000 + least n) ≤ 2 ^ 61 := by
    intro n
    have : MidScan.midExcess n ≤ 35 := by unfold MidScan.midExcess; split_ifs <;> omega
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((least_le n 0 (by omega)).trans this) _)).trans (by decide)
  have e4 : ((ONE / 10000 : ℕ) : ℚ) = ONE / 10000 := by
    rw [show ONE / 10000 = 109951162777600 by decide]; norm_num [ONE]
  obtain ⟨T, eT, hT61, Tmid, Thigh⟩ : ∃ T : ℕ,
      cond (Nat.blt s 540005) (ONE / 10000 * (10000 + least ((s + 1) / 6))) (ONE / 10000 * 10013) = T ∧ T ≤ 2 ^ 61 ∧
      (∀ n, s < 540005 → (s + 1) / 6 ≤ n → n ≤ (s + 1) / 6 + 15 → (T : ℚ) ≤ ONE * (1 + (MidScan.midExcess n : ℚ) / 10 ^ 4)) ∧
      (540005 ≤ s → (T : ℚ) = ONE * (10013 / 10000)) := by
    refine ⟨_, rfl, ?_, fun n hn h1 h2 => ?_, fun hn => ?_⟩
    · cases Nat.blt s 540005
      · rw [cond_false]; decide
      · rw [cond_true]; exact hT _
    · rw [show Nat.blt s 540005 = true by rwa [Nat.blt_eq], cond_true]
      have hm := least_le ((s + 1) / 6) (n - (s + 1) / 6) (by omega)
      rw [Nat.add_sub_cancel' h1] at hm
      refine (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _))).trans (le_of_eq ?_)
      rw [Nat.cast_mul, e4]
      push_cast
      ring
    · rw [show Nat.blt s 540005 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, cond_false, Nat.cast_mul, e4]
      push_cast
      ring
  unfold grp at hr ⊢
  simp only [force_eq] at hr ⊢
  rw [eSp, eSq, tp1, tq1, tp2, tq2, tp3, tq3, eG, emk, eT] at hr ⊢
  simp only [eO, emul, packed_add] at hr ⊢
  have pass : ∀ (b : Bool) (x : ℕ), cond b x 0 ≠ 0 → b = true ∧ cond b x 0 = x := by
    intro b x h; cases b <;> simp_all
  refine ⟨_, _, (pass _ _ hr).2, ?_⟩
  have hb := (pass _ _ hr).1
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hb
  obtain ⟨⟨⟨hl, hu⟩, h1⟩, h2⟩ := hb
  refine ⟨?_, h2⟩
  clear hr h2
  have ha1 : scanScale * 1024 / (s + 96) ≤ 2 ^ 33 :=
    (Nat.div_le_div_left (show 2 ^ 17 ≤ s + 96 by omega) (by norm_num)).trans (by decide)
  have ha2 : (scanScale * 1024 + s) / (s + 1) ≤ 2 ^ 33 + 1 := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    have : scanScale * 1024 = 2 ^ 33 * 2 ^ 17 := by decide
    omega
  have c1 : ((scanScale * 1024 / (s + 96) : ℕ) : ℚ) ≤ scanScale * 1024 / (s + 96) := by
    exact_mod_cast Nat.cast_div_le (α := ℚ) (m := scanScale * 1024) (n := s + 96)
  have c2 : (scanScale : ℚ) * 1024 / (s + 1) ≤ (((scanScale * 1024 + s) / (s + 1) : ℕ) : ℚ) := by
    have := ceil_ge (scanScale * 1024) (s + 1) (by omega)
    rw [show scanScale * 1024 + (s + 1) - 1 = scanScale * 1024 + s by omega] at this
    exact_mod_cast this
  obtain ⟨a1, ea1⟩ : ∃ a, scanScale * 1024 / (s + 96) = a := ⟨_, rfl⟩
  obtain ⟨a2, ea2⟩ : ∃ a, (scanScale * 1024 + s) / (s + 1) = a := ⟨_, rfl⟩
  rw [ea1] at hl hu ha1 c1
  rw [ea2] at hl hu ha2 c2
  have prod : ∀ x a : ℕ, x ≤ 2 ^ 45 → a ≤ 2 ^ 33 + 1 → x * a ≤ 2 ^ 78 + 2 ^ 45 := fun x a hx ha =>
    (Nat.mul_le_mul hx ha).trans (by norm_num)
  have low := guard_lanes _ _ 96 (fun k hk => by
      have := prod _ a1 (hP k hk) (by omega); omega)
    (fun k hk => (Nat.add_le_add (prod _ a2 (hQ k hk) ha2) (by decide : ONE * 1024 ≤ 2 ^ 71)).trans (by norm_num)) hl
  have up := guard_lanes _ _ 96 (fun k hk => by
      have := prod _ a1 (hQ k hk) (by omega); have := he k; omega)
    (fun k hk => by
      have := prod _ a2 (hP k hk) ha2; omega) hu
  clear hl hu
  -- the real values
  have hN : ∀ k, (ONE : ℚ) * stepSum exactEnds 1 (s + k) = ONE * stepSum exactEnds 1 s +
      scanScale * (∑ j ∈ range k, (p j : ℚ) / (s + 1 + j) - ∑ j ∈ range k, (q j : ℚ) / (s + 1 + j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (ONE : ℚ) = scanScale * 10 ^ 6 := by norm_num [ONE, scanScale]
      rw [← add_assoc, stepSum_succ, mul_add, ih, show s + k + 1 = s + 1 + k by omega, hjump, sum_range_succ, sum_range_succ, e]
      push_cast
      field_simp
      ring
  have frac : ∀ (f : ℕ → ℕ) (k : ℕ), k < 96 →
      ((∑ j ∈ range (k + 1), f j : ℕ) : ℚ) / (s + 96) ≤ ∑ j ∈ range (k + 1), (f j : ℚ) / (s + 1 + j) ∧
      ∑ j ∈ range (k + 1), (f j : ℚ) / (s + 1 + j) ≤ ((∑ j ∈ range (k + 1), f j : ℕ) : ℚ) / (s + 1) := by
    intro f k hk
    rw [Nat.cast_sum, sum_div, sum_div]
    constructor <;> refine sum_le_sum fun j hj => div_le_div_of_nonneg_left (by clear * -; positivity) (by clear * -; positivity) ?_
    · have : (j : ℚ) ≤ 95 := by exact_mod_cast (show j ≤ 95 by have := mem_range.1 hj; omega)
      linarith
    · have : (0 : ℚ) ≤ j := by clear * -; positivity
      linarith
  have S0 : (0 : ℚ) ≤ scanScale := by clear * -; positivity
  have h0 : (0 : ℚ) < ONE := by exact_mod_cast (by decide : 0 < ONE)
  have hlow : ∀ k < 96, (ONE : ℚ) ≤ ONE * stepSum exactEnds 1 (s + (k + 1)) := by
    intro k hk
    have t := lane_test (low k hk) c2 c1
    have t3 := mul_le_mul_of_nonneg_left (frac p k hk).1 S0
    have t4 := mul_le_mul_of_nonneg_left (frac q k hk).2 S0
    rw [hN]
    linear_combination t + t3 + t4 + h.1.2
  have hup : ∀ k < 96, e k = 0 → (ONE : ℚ) * stepSum exactEnds 1 (s + (k + 1)) ≤ T := by
    intro k hk e0
    have t := up k hk
    rw [e0, add_zero] at t
    have t := lane_test t c2 c1
    have t3 := mul_le_mul_of_nonneg_left (frac q k hk).1 S0
    have t4 := mul_le_mul_of_nonneg_left (frac p k hk).2 S0
    rw [hN]
    linear_combination t + t3 + t4 + h.2.2.2
  have moment : ∀ f : ℕ → ℕ,
      96 * (∑ j ∈ range 96, f j) - ∑ k ∈ range 96, ∑ j ∈ range (k + 1), f j = ∑ j ∈ range 96, j * f j ∧
      (∑ j ∈ range 96, j * f j) * (s + 1) ≤ (∑ j ∈ range 96, f j) * ((s + 1) * (s + 1)) := by
    intro f
    have e : ∀ n, ∑ k ∈ range n, ∑ j ∈ range (k + 1), f j + ∑ j ∈ range n, j * f j = n * ∑ j ∈ range n, f j := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ (fun k => ∑ j ∈ range (k + 1), f j), sum_range_succ (fun j => j * f j), sum_range_succ f]
        linear_combination ih
    refine ⟨by have := e 96; omega, ?_⟩
    rw [← mul_assoc, sum_mul (range 96) f]
    refine Nat.mul_le_mul_right _ (sum_le_sum fun j hj => ?_)
    rw [mul_comm (f j)]
    exact Nat.mul_le_mul_right _ (by have := mem_range.1 hj; omega)
  rw [(moment p).1, (moment q).1] at h1 ⊢
  have carry : ∀ f : ℕ → ℕ,
      let B3 := (s + 1) * (s + 1) * (s + 1)
      let L := scanScale * ((∑ j ∈ range 96, f j) * ((s + 1) * (s + 1)) - (∑ j ∈ range 96, j * f j) * (s + 1))
      let U := scanScale * ((∑ j ∈ range 96, f j) * ((s + 1) * (s + 1)) - (∑ j ∈ range 96, j * f j) * (s + 1) +
        95 * ∑ j ∈ range 96, j * f j)
      (((L / B3 : ℕ)) : ℚ) ≤ scanScale * ∑ j ∈ range 96, (f j : ℚ) / (s + 1 + j) ∧
      (scanScale : ℚ) * ∑ j ∈ range 96, (f j : ℚ) / (s + 1 + j) ≤ (((U + B3 - 1) / B3 : ℕ) : ℚ) := by
    intro f B3 L U
    have t := tangent_sum f (s + 1) (by positivity)
    have hle := (moment f).2
    have eB : ((B3 : ℕ) : ℚ) = (s + 1) ^ 3 := by simp only [B3]; push_cast; ring
    constructor
    · refine Nat.cast_div_le.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left t.1 S0))
      rw [eB]
      simp only [L]
      rw [Nat.cast_mul, Nat.cast_sub hle]
      push_cast
      ring
    · refine (mul_le_mul_of_nonneg_left t.2 S0).trans (le_trans (b := (U : ℚ) / B3) (le_of_eq ?_) ?_)
      · rw [eB]
        simp only [U]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]
        push_cast
        ring
      · exact ceil_ge U B3 (by positivity)
  have cp := carry p
  have cq := carry q
  simp only at cp cq
  have e96 := hN 96
  rw [mul_sub] at e96
  refine ⟨⟨fun t h6 ht => ?_, ?_⟩, fun n hn ht h54 => ?_, fun t ht1 ht => ?_, ?_⟩
  · rcases Nat.lt_or_ge s t with c | c
    · obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
      exact le_of_mul_le_mul_left (by rw [mul_one]; exact hlow k (by omega)) h0
    · exact h.1.1 t h6 c
  · have ev : ∀ (x : ℚ) (a b : ℕ), ONE ≤ v + a - b → v + a ≤ x + b → ((v + a - b : ℕ) : ℚ) ≤ x := by
      intro x a b hab hx
      have : 0 < ONE := by decide
      have : ((v + a - b : ℕ) : ℚ) + b = v + a := by exact_mod_cast Nat.sub_add_cancel (show b ≤ v + a by omega)
      linarith
    refine ev _ _ _ h1 ?_
    linear_combination cp.1 + cq.2 + h.1.2 - e96
  · rcases Nat.lt_or_ge s (6 * n) with c | c
    · obtain ⟨k, ek⟩ : ∃ k, 6 * n = s + (k + 1) := ⟨6 * n - s - 1, by omega⟩
      rw [ek]
      exact le_of_mul_le_mul_left ((hup k (by omega) (hmid k (by omega))).trans (Tmid n (by omega) (by omega) (by omega))) h0
    · exact h.2.1 n hn c h54
  · rcases Nat.lt_or_ge s t with c | c
    · obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
      have := hup k (by omega) (hhigh (by omega) k)
      rw [Thigh (by omega)] at this
      exact le_of_mul_le_mul_left this h0
    · exact h.2.2.1 t ht1 c
  · have ev : ∀ (x : ℚ) (a b : ℕ), x + b ≤ u + a → x ≤ ((u + a - b : ℕ) : ℚ) := by
      intro x a b hx
      have : (u : ℚ) + a ≤ ((u + a - b : ℕ) : ℚ) + b := by exact_mod_cast (show u + a ≤ u + a - b + b by omega)
      linarith
    refine ev _ _ _ ?_
    linear_combination cp.2 + cq.1 + h.2.2.2 + e96

/-- `m` groups over any slot number `X` that holds the slots of these points -/
theorem groups_sound (m : ℕ) : ∀ s X v u : ℕ, JointRun s v u → 2 ^ 17 ≤ s → s % 96 = 5 → v + u < 2 ^ 64 →
    X = packed (fun k => slot exactEnds 1 (s + 1 + k)) (96 * m) → ∀ c : ℕ → ℕ → ℕ, groups ones free m s X v u c ≠ 0 →
    ∃ v' u', groups ones free m s X v u c = c v' u' ∧ JointRun (s + 96 * m) v' u' ∧ v' + u' < 2 ^ 64 := by
  induction m with
  | zero => intro s X v u h _ _ hv _ c _; exact ⟨v, u, rfl, h, hv⟩
  | succ m ih =>
    intro s X v u h hs h5 hv hX c hr
    have e : groups ones free (m + 1) s X v u c = force (Nat.land X (mask80 * ones)) fun x => grp ones free s x v u fun v u =>
        force (s + 96) fun s => force (Nat.shiftRight X 7680) fun X => groups ones free m s X v u c := rfl
    have split : X = packed (fun k => slot exactEnds 1 (s + 1 + k)) 96 +
        (2 ^ 80) ^ 96 * packed (fun k => slot exactEnds 1 (s + 96 + 1 + k)) (96 * m) := by
      rw [hX, show 96 * (m + 1) = 96 + 96 * m by ring, packed_mul]
      unfold packed
      rw [sum_range_add]
      exact congrArg _ (sum_congr rfl fun k _ => by
        beta_reduce
        rw [pow_add, show s + 1 + (96 + k) = s + 96 + 1 + k by ring]; ring)
    have lt := packed_lt (fun k => slot exactEnds 1 (s + 1 + k)) 96 fun k _ => by
      obtain ⟨p, q, h1, -, h3, h4⟩ := jumps (s + 1 + k)
      omega
    have eL : Nat.land X (mask80 * ones) = packed (fun k => slot exactEnds 1 (s + 1 + k)) 96 := by
      rw [low_lanes, split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    have eH : Nat.shiftRight X 7680 = packed (fun k => slot exactEnds 1 (s + 96 + 1 + k)) (96 * m) := by
      refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
      rw [show 2 ^ 7680 = (2 ^ 80) ^ 96 from pow_mul 2 80 96, split, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt lt, zero_add]
    rw [e, force_eq, eL] at hr ⊢
    obtain ⟨v1, u1, e1, h1, hv1⟩ := grp_sound h hs h5 hv _ hr
    rw [e1] at hr ⊢
    simp only [force_eq] at hr ⊢
    obtain ⟨v2, u2, e2, h2, hv2⟩ := ih (s + 96) _ v1 u1 h1 (by omega) (by omega) hv1 eH c hr
    refine ⟨v2, u2, e2, ?_, hv2⟩
    rwa [show s + 96 * (m + 1) = s + 96 + 96 * m by ring]

/-- `k` blocks: the slots of each block are those of `blockSlots` -/
theorem sweep_sound (k : ℕ) : ∀ s v u : ℕ, JointRun s v u → 2 ^ 17 ≤ s → s % 96 = 5 → v + u < 2 ^ 64 → ∀ c : ℕ → ℕ → ℕ,
    sweepJ exactEnds ones free k s v u c ≠ 0 →
    ∃ v' u', sweepJ exactEnds ones free k s v u c = c v' u' ∧ JointRun (s + 1536 * k) v' u' := by
  induction k with
  | zero => intro s v u h _ _ _ c _; exact ⟨v, u, rfl, h⟩
  | succ k ih =>
    intro s v u h hs h5 hv c hr
    have e : sweepJ exactEnds ones free (k + 1) s v u c = force (FastSlots.fastSlots 1 s 1536 exactEnds 0) fun X =>
        groups ones free 16 s X v u fun v u => force (s + 1536) fun s => sweepJ exactEnds ones free k s v u c := rfl
    have hX : FastSlots.fastSlots 1 s 1536 exactEnds 0 = packed (fun k => slot exactEnds 1 (s + 1 + k)) (96 * 16) := by
      rw [FastSlots.fastSlots_eq, blockSlots_eq 1 s 1536 exactEnds 0 fun e he => (exactEnds_bounded e he).2, zero_add]
      exact sum_congr rfl fun p _ => by rw [pow_mul]
    rw [e, force_eq] at hr ⊢
    obtain ⟨v1, u1, e1, h1, hv1⟩ := groups_sound 16 s _ v u h hs h5 hv hX _ hr
    rw [e1] at hr ⊢
    simp only [force_eq] at hr ⊢
    obtain ⟨v2, u2, e2, h2⟩ := ih (s + 1536) v1 u1 h1 (by omega) (by omega) hv1 c hr
    refine ⟨v2, u2, e2, ?_⟩
    rwa [show s + 1536 * (k + 1) = s + 1536 + 1536 * k by ring]

/-- one checked link of the joint scan extends the range by `k` blocks of 1536 -/
theorem JointRun.go {T v u : ℕ} (h : JointRun T v u) (k : ℕ) {v' u' : ℕ}
    (hs : 2 ^ 17 ≤ T ∧ T % 96 = 5 ∧ v + u < 2 ^ 64 := by decide) (hc : goJ k T v u v' u' = 1 := by decide +kernel) :
    JointRun (T + 1536 * k) v' u' := by
  unfold goJ at hc
  rw [forceL_eq, forceL_eq] at hc
  simp only [force_eq] at hc
  rw [show ends packedRows = exactEnds from rfl] at hc
  obtain ⟨a, b, e, h1⟩ := sweep_sound k T v u h hs.1 hs.2.1 hs.2.2 _ (by rw [hc]; exact one_ne_zero)
  rw [e] at hc
  have hc := of_cond _ hc
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hc
  rwa [hc.1, hc.2] at h1

/-- `F_1 ≥ 1` on `6..T` -/
theorem JointRun.lower {T v u : ℕ} (h : JointRun T v u) (t : ℕ) (h6 : 6 ≤ t) (ht : t ≤ T) :
    1 ≤ coverSum 6 420 tableWeight 1 t := by
  rw [coverSum_table_eq]; exact h.1.1 t h6 ht

/-- the middle bound at `6n` -/
theorem JointRun.mid {T v u : ℕ} (h : JointRun T v u) (n : ℕ) (hn : 298 ≤ n) (h1 : 6 * n ≤ T) (h2 : 6 * n ≤ 540000) :
    coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + (MidScan.midExcess n : ℚ) / 10 ^ 4 := by
  rw [coverSum_table_eq]; exact h.2.1 n hn h1 h2

/-- the cap `1.0013` from `540006` on -/
theorem JointRun.high {T v u : ℕ} (h : JointRun T v u) (t : ℕ) (h1 : 540006 ≤ t) (ht : t ≤ T) :
    coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 := by
  rw [coverSum_table_eq]; exact h.2.2.1 t h1 ht

end
end JointScan

end

section -- ExactScanLink1
-- Link file 1 of the exact scan for divisor 1.

namespace ExactScan

-- Link 1 of the exact scan for divisor 1.
def exactLink1 : CoverRun 1 8 1099514120557056802 := (CoverRun.start 1).go 8
-- Link 2 of the exact scan for divisor 1.
def exactLink2 : CoverRun 1 16 1099916970208352904 := exactLink1.go 8
-- Link 3 of the exact scan for divisor 1.
def exactLink3 : CoverRun 1 24 1099760518278956557 := exactLink2.go 8
-- Link 4 of the exact scan for divisor 1.
def exactLink4 : CoverRun 1 32 1099641651663811088 := exactLink3.go 8

end ExactScan
end

section -- ExactScanLink2
-- Link file 2 of the exact scan for divisor 1.

namespace ExactScan

-- Link 5 of the exact scan for divisor 1.
def exactLink5 : CoverRun 1 40 1099621012266668378 := exactLink4.go 8
-- Link 6 of the exact scan for divisor 1.
def exactLink6 : CoverRun 1 48 1099771118824530437 := exactLink5.go 8
-- Link 7 of the exact scan for divisor 1.
def exactLink7 : CoverRun 1 56 1100103654888781814 := exactLink6.go 8
-- Link 8 of the exact scan for divisor 1.
def exactLink8 : CoverRun 1 64 1099785210651204459 := exactLink7.go 8

end ExactScan
end

section -- ExactScanLink3
-- Link file 3 of the exact scan for divisor 1.

namespace ExactScan

-- Link 9 of the exact scan for divisor 1.
def exactLink9 : CoverRun 1 72 1099574684089530694 := exactLink8.go 8
-- Link 10 of the exact scan for divisor 1.
def exactLink10 : CoverRun 1 80 1099641285940668777 := exactLink9.go 8
-- Link 11 of the exact scan for divisor 1.
def exactLink11 : CoverRun 1 88 1099743936529867517 := exactLink10.go 8
-- Link 12 of the exact scan for divisor 1.
def exactLink12 : CoverRun 1 96 1099901588470762872 := exactLink11.go 8

end ExactScan
end

section -- ExactScanLink4
-- Link file 4 of the exact scan for divisor 1.

namespace ExactScan

-- Link 13 of the exact scan for divisor 1.
def exactLink13 : CoverRun 1 104 1099804786172804022 := exactLink12.go 8
-- Link 14 of the exact scan for divisor 1.
def exactLink14 : CoverRun 1 112 1099929880060333356 := exactLink13.go 8
-- Link 15 of the exact scan for divisor 1.
def exactLink15 : CoverRun 1 120 1099710289815462308 := exactLink14.go 8
-- Link 16 of the exact scan for divisor 1.
def exactLink16 : CoverRun 1 128 1099541208829175760 := exactLink15.go 8

end ExactScan
end

section -- ExactScanLink5
-- Link file 5 of the exact scan for divisor 1.

namespace ExactScan

-- Link 17 of the exact scan for divisor 1.
def exactLink17 : CoverRun 1 136 1100017320677795676 := exactLink16.go 8
-- Link 18 of the exact scan for divisor 1.
def exactLink18 : CoverRun 1 144 1099808672309135781 := exactLink17.go 8
-- Link 19 of the exact scan for divisor 1.
def exactLink19 : CoverRun 1 152 1099586273320885005 := exactLink18.go 8
-- Link 20 of the exact scan for divisor 1.
def exactLink20 : CoverRun 1 160 1099854718523012961 := exactLink19.go 8

end ExactScan
end

section -- MidScanLink1
-- Link file 1 of the scan of the first sum over the middle range.

/-! Links 1 to 4 of the upward scan of `F_1`, 8 blocks of 1024 each. -/

namespace MidScan

-- Link 1 of the middle range scan.
def link1 : Upto 8 1000003 := Upto.start.go
-- Link 2 of the middle range scan.
def link2 : Upto 16 1000370 := link1.go
-- Link 3 of the middle range scan.
def link3 : Upto 24 1000228 := link2.go
-- Link 4 of the middle range scan.
def link4 : Upto 32 1000120 := link3.go

end MidScan
end

section -- MidScanLink2
-- Link file 2 of the scan of the first sum over the middle range.

/-! Links 5 to 8 of the upward scan of `F_1`, 8 blocks of 1024 each. -/

namespace MidScan

-- Link 5 of the middle range scan.
def link5 : Upto 40 1000102 := link4.go
-- Link 6 of the middle range scan.
def link6 : Upto 48 1000239 := link5.go
-- Link 7 of the middle range scan.
def link7 : Upto 56 1000542 := link6.go
-- Link 8 of the middle range scan.
def link8 : Upto 64 1000253 := link7.go

end MidScan
end

section -- MidScanLink3
-- Link file 3 of the scan of the first sum over the middle range.

/-! Links 9 to 12 of the upward scan of `F_1`, 8 blocks of 1024 each. -/

namespace MidScan

-- Link 9 of the middle range scan.
def link9 : Upto 72 1000062 := link8.go
-- Link 10 of the middle range scan.
def link10 : Upto 80 1000123 := link9.go
-- Link 11 of the middle range scan.
def link11 : Upto 88 1000217 := link10.go
-- Link 12 of the middle range scan.
def link12 : Upto 96 1000361 := link11.go

end MidScan
end

section -- MidScanLink4
-- Link file 4 of the scan of the first sum over the middle range.

/-! Links 13 to 16 of the upward scan of `F_1`, 8 blocks of 1024 each. -/

namespace MidScan

-- Link 13 of the middle range scan.
def link13 : Upto 104 1000273 := link12.go
-- Link 14 of the middle range scan.
def link14 : Upto 112 1000387 := link13.go
-- Link 15 of the middle range scan.
def link15 : Upto 120 1000188 := link14.go
-- Link 16 of the middle range scan.
def link16 : Upto 128 1000035 := link15.go

end MidScan
end

section -- MidScanLink5
-- Link file 5 of the scan of the first sum over the middle range.

/-! Links 17 to 20 of the upward scan of `F_1`, 8 blocks of 1024 each. -/

namespace MidScan

-- Link 17 of the middle range scan.
def link17 : Upto 136 1000469 := link16.go
-- Link 18 of the middle range scan.
def link18 : Upto 144 1000280 := link17.go
-- Link 19 of the middle range scan.
def link19 : Upto 152 1000078 := link18.go
-- Link 20 of the middle range scan.
def link20 : Upto 160 1000323 := link19.go

end MidScan
end

section -- JointScanLink1
-- Link file 1 of the joint scan of the first sum.


/-! Links 1 to 10 of the joint scan of `F_1`, up to 516,101. -/

namespace JointScan

-- Link 1 of the joint scan: the three bounds of the first sum hold up to 184,325.
def jointHalf1 : JointRun 165893 1099586517189224118 1099597442984339188 :=
  (JointRun.of ExactScan.exactLink18 MidScan.link18).go 12
def jointLink1 : JointRun 184325 1099550943790745982 1099561945962249424 :=
  jointHalf1.go 12
-- Link 2 of the joint scan: the three bounds of the first sum hold up to 221,189.
def jointHalf2 : JointRun 202757 1100031234783066064 1100042293831893871 :=
  jointLink1.go 12
def jointLink2 : JointRun 221189 1099771379670427429 1099782481769535620 :=
  jointHalf2.go 12
-- Link 3 of the joint scan: the three bounds of the first sum hold up to 258,053.
def jointHalf3 : JointRun 239621 1099803217470867818 1099814352992613303 :=
  jointLink2.go 12
def jointLink3 : JointRun 258053 1100310074744105531 1100321236866963627 :=
  jointHalf3.go 12
-- Link 4 of the joint scan: the three bounds of the first sum hold up to 294,917.
def jointHalf4 : JointRun 276485 1099550006243044978 1099561189819302216 :=
  jointLink3.go 12
def jointLink4 : JointRun 294917 1099639268003406603 1099650469158601744 :=
  jointHalf4.go 12
-- Link 5 of the joint scan: the three bounds of the first sum hold up to 331,781.
def jointHalf5 : JointRun 313349 1099754397593594094 1099765613290925891 :=
  jointLink4.go 12
def jointLink5 : JointRun 331781 1099639759968800195 1099650987847528678 :=
  jointHalf5.go 12
-- Link 6 of the joint scan: the three bounds of the first sum hold up to 368,645.
def jointHalf6 : JointRun 350213 1100186600909640302 1100197839106962866 :=
  jointLink5.go 12
def jointLink6 : JointRun 368645 1099792997235360371 1099804244229452387 :=
  jointHalf6.go 12
-- Link 7 of the joint scan: the three bounds of the first sum hold up to 405,509.
def jointHalf7 : JointRun 387077 1099668794518675579 1099680049101069854 :=
  jointLink6.go 12
def jointLink7 : JointRun 405509 1099833940211612114 1099845201357009595 :=
  jointHalf7.go 12
-- Link 8 of the joint scan: the three bounds of the first sum hold up to 442,373.
def jointHalf8 : JointRun 423941 1099533431847212064 1099544698721989072 :=
  jointLink7.go 12
def jointLink8 : JointRun 442373 1099743674561395065 1099754946466045728 :=
  jointHalf8.go 12
-- Link 9 of the joint scan: the three bounds of the first sum hold up to 479,237.
def jointHalf9 : JointRun 460805 1099520132667033686 1099531408996942097 :=
  jointLink8.go 12
def jointLink9 : JointRun 479237 1099763044298893644 1099774324563036032 :=
  jointHalf9.go 12
-- Link 10 of the joint scan: the three bounds of the first sum hold up to 516,101.
def jointHalf10 : JointRun 497669 1099950192252194497 1099961476013925338 :=
  jointLink9.go 12
def jointLink10 : JointRun 516101 1099737079464948347 1099748366364532460 :=
  jointHalf10.go 12

end JointScan
end

section -- JointScanLink2
-- Link file 2 of the joint scan of the first sum.

/-! Links 11 to 20 of the joint scan of `F_1`, up to 884,741. -/

namespace JointScan

-- Link 11 of the joint scan: the three bounds of the first sum hold up to 552,965.
def jointHalf11 : JointRun 534533 1099575316598168456 1099586606317088237 :=
  jointLink10.go 12
def jointLink11 : JointRun 552965 1099692033021470590 1099703325283152923 :=
  jointHalf11.go 12
-- Link 12 of the joint scan: the three bounds of the first sum hold up to 589,829.
def jointHalf12 : JointRun 571397 1100026723797711958 1100038018356878576 :=
  jointLink11.go 12
def jointLink12 : JointRun 589829 1099880533904074543 1099891830547541654 :=
  jointHalf12.go 12
-- Link 13 of the joint scan: the three bounds of the first sum hold up to 626,693.
def jointHalf13 : JointRun 608261 1099759778603260341 1099771077147458223 :=
  jointLink12.go 12
def jointLink13 : JointRun 626693 1099916914527511477 1099928214805945818 :=
  jointHalf13.go 12
-- Link 14 of the joint scan: the three bounds of the first sum hold up to 663,557.
def jointHalf14 : JointRun 645125 1099806545413430902 1099817847278623283 :=
  jointLink13.go 12
def jointLink14 : JointRun 663557 1099632162774128642 1099643466098775648 :=
  jointHalf14.go 12
-- Link 15 of the joint scan: the three bounds of the first sum hold up to 700,421.
def jointHalf15 : JointRun 681989 1099789027417167357 1099800332080378406 :=
  jointLink14.go 12
def jointLink15 : JointRun 700421 1099693456771340767 1099704762670052168 :=
  jointHalf15.go 12
-- Link 16 of the joint scan: the three bounds of the first sum hold up to 737,285.
def jointHalf16 : JointRun 718853 1099617551850109316 1099628858889865515 :=
  jointLink15.go 12
def jointLink16 : JointRun 737285 1099843180260123182 1099854488356441682 :=
  jointHalf16.go 12
-- Link 17 of the joint scan: the three bounds of the first sum hold up to 774,149.
def jointHalf17 : JointRun 755717 1099877591609417951 1099888900688194146 :=
  jointLink16.go 12
def jointLink17 : JointRun 774149 1099773988897983348 1099785298888554224 :=
  jointHalf17.go 12
-- Link 18 of the joint scan: the three bounds of the first sum hold up to 811,013.
def jointHalf18 : JointRun 792581 1099730964180108764 1099742275022054022 :=
  jointLink17.go 12
def jointLink18 : JointRun 811013 1099761981486406042 1099773293119541852 :=
  jointHalf18.go 12
-- Link 19 of the joint scan: the three bounds of the first sum hold up to 847,877.
def jointHalf19 : JointRun 829445 1099892599879189695 1099903912253431676 :=
  jointLink18.go 12
def jointLink19 : JointRun 847877 1100040124548604029 1100051437615854325 :=
  jointHalf19.go 12
-- Link 20 of the joint scan: the three bounds of the first sum hold up to 884,741.
def jointHalf20 : JointRun 866309 1099843209749566137 1099854523466069193 :=
  jointLink19.go 12
def jointLink20 : JointRun 884741 1099839459016748640 1099850773342456327 :=
  jointHalf20.go 12

end JointScan
end

section -- JointScanLink3
-- Link file 3 of the joint scan of the first sum.

/-! Links 21 to 30 of the joint scan of `F_1`, up to 1,253,381. -/

namespace JointScan

-- Link 21 of the joint scan: the three bounds of the first sum hold up to 921,605.
def jointHalf21 : JointRun 903173 1099799758236759255 1099811073134080979 :=
  jointLink20.go 12
def jointLink21 : JointRun 921605 1100077912054895601 1100089227490808886 :=
  jointHalf21.go 12
-- Link 22 of the joint scan: the three bounds of the first sum hold up to 958,469.
def jointHalf22 : JointRun 940037 1099922914780150527 1099934230722175221 :=
  jointLink21.go 12
def jointLink22 : JointRun 958469 1099847470946351357 1099858787365349481 :=
  jointHalf22.go 12
-- Link 23 of the joint scan: the three bounds of the first sum hold up to 995,333.
def jointHalf23 : JointRun 976901 1099906368722003263 1099917685591386612 :=
  jointLink22.go 12
def jointLink23 : JointRun 995333 1099799595153252315 1099810912449714075 :=
  jointHalf23.go 12
-- Link 24 of the joint scan: the three bounds of the first sum hold up to 1,032,197.
def jointHalf24 : JointRun 1013765 1099568389131108982 1099579706830609879 :=
  jointLink23.go 12
def jointLink24 : JointRun 1032197 1099636821777855813 1099648139859036046 :=
  jointHalf24.go 12
-- Link 25 of the joint scan: the three bounds of the first sum hold up to 1,069,061.
def jointHalf25 : JointRun 1050629 1099658902406794821 1099670220849067029 :=
  jointLink24.go 12
def jointLink25 : JointRun 1069061 1099560808883743510 1099572127668700701 :=
  jointHalf25.go 12
-- Link 26 of the joint scan: the three bounds of the first sum hold up to 1,105,925.
def jointHalf26 : JointRun 1087493 1099696748115483483 1099708067226205118 :=
  jointLink25.go 12
def jointLink26 : JointRun 1105925 1099768139041089581 1099779458461376047 :=
  jointHalf26.go 12
-- Link 27 of the joint scan: the three bounds of the first sum hold up to 1,142,789.
def jointHalf27 : JointRun 1124357 1099927604865979626 1099938924581383023 :=
  jointLink26.go 12
def jointLink27 : JointRun 1142789 1099885487868402742 1099896807863916397 :=
  jointHalf27.go 12
-- Link 28 of the joint scan: the three bounds of the first sum hold up to 1,179,653.
def jointHalf28 : JointRun 1161221 1099895184137133162 1099906504400280212 :=
  jointLink27.go 12
def jointLink28 : JointRun 1179653 1099832989802517084 1099844310320447804 :=
  jointHalf28.go 12
-- Link 29 of the joint scan: the three bounds of the first sum hold up to 1,216,517.
def jointHalf29 : JointRun 1198085 1099890858623539897 1099902179384703823 :=
  jointLink28.go 12
def jointLink29 : JointRun 1216517 1099823645711047467 1099834966704650285 :=
  jointHalf29.go 12
-- Link 30 of the joint scan: the three bounds of the first sum hold up to 1,253,381.
def jointHalf30 : JointRun 1234949 1099663650692000577 1099674971907237375 :=
  jointLink29.go 12
def jointLink30 : JointRun 1253381 1099846988475684275 1099858309903126854 :=
  jointHalf30.go 12

end JointScan
end

section -- JointScanLink4
-- Link file 4 of the joint scan of the first sum.

/-! Links 31 to 40 of the joint scan of `F_1`, up to 1,622,021. -/

namespace JointScan

-- Link 31 of the joint scan: the three bounds of the first sum hold up to 1,290,245.
def jointHalf31 : JointRun 1271813 1099991837269986995 1100003158899793699 :=
  jointLink30.go 12
def jointLink31 : JointRun 1290245 1099854960869705293 1099866282694132563 :=
  jointHalf31.go 12
-- Link 32 of the joint scan: the three bounds of the first sum hold up to 1,327,109.
def jointHalf32 : JointRun 1308677 1099818472455515769 1099829794466506121 :=
  jointLink31.go 12
def jointLink32 : JointRun 1327109 1099787464938649559 1099798787127679789 :=
  jointHalf32.go 12
-- Link 33 of the joint scan: the three bounds of the first sum hold up to 1,363,973.
def jointHalf33 : JointRun 1345541 1099818993494418228 1099830315854812645 :=
  jointLink32.go 12
def jointLink33 : JointRun 1363973 1099866057527892839 1099877380052260457 :=
  jointHalf33.go 12
-- Link 34 of the joint scan: the three bounds of the first sum hold up to 1,400,837.
def jointHalf34 : JointRun 1382405 1100031118726443261 1100042441408572550 :=
  jointLink33.go 12
def jointLink34 : JointRun 1400837 1099937693648148795 1099949016481814713 :=
  jointHalf34.go 12
-- Link 35 of the joint scan: the three bounds of the first sum hold up to 1,437,701.
def jointHalf35 : JointRun 1419269 1099819403027827020 1099830726007196097 :=
  jointLink34.go 12
def jointLink35 : JointRun 1437701 1099685972265158214 1099697295384319692 :=
  jointHalf35.go 12
-- Link 36 of the joint scan: the three bounds of the first sum hold up to 1,474,565.
def jointHalf36 : JointRun 1456133 1099813935252125864 1099825258506568318 :=
  jointLink35.go 12
def jointLink36 : JointRun 1474565 1099892853330520576 1099904176715134288 :=
  jointHalf36.go 12
-- Link 37 of the joint scan: the three bounds of the first sum hold up to 1,511,429.
def jointHalf37 : JointRun 1492997 1099916969807644349 1099928293317207381 :=
  jointLink36.go 12
def jointLink37 : JointRun 1511429 1099949361618074180 1099960685248133420 :=
  jointHalf37.go 12
-- Link 38 of the joint scan: the three bounds of the first sum hold up to 1,548,293.
def jointHalf38 : JointRun 1529861 1099870550189485599 1099881873935598972 :=
  jointLink37.go 12
def jointLink38 : JointRun 1548293 1099891214611331933 1099902538469415952 :=
  jointHalf38.go 12
-- Link 39 of the joint scan: the three bounds of the first sum hold up to 1,585,157.
def jointHalf39 : JointRun 1566725 1099790386465148423 1099801710431808280 :=
  jointLink38.go 12
def jointLink39 : JointRun 1585157 1099743302855802493 1099754626926695799 :=
  jointHalf39.go 12
-- Link 40 of the joint scan: the three bounds of the first sum hold up to 1,622,021.
def jointHalf40 : JointRun 1603589 1099789412814883420 1099800736986260631 :=
  jointLink39.go 12
def jointLink40 : JointRun 1622021 1099872745977195629 1099884070246113835 :=
  jointHalf40.go 12

end JointScan
end

section -- JointScanLink5
-- Link file 5 of the joint scan of the first sum.

/-! Links 41 to 50 of the joint scan of `F_1`, up to 1,958,405. -/

namespace JointScan

-- Link 41 of the joint scan: the three bounds of the first sum hold up to 1,658,885.
def jointHalf41 : JointRun 1640453 1099942716013647401 1099954040376538561 :=
  jointLink40.go 12
def jointLink41 : JointRun 1658885 1099917889627558091 1099929214081229705 :=
  jointHalf41.go 12
-- Link 42 of the joint scan: the three bounds of the first sum hold up to 1,695,749.
def jointHalf42 : JointRun 1677317 1099852544855210185 1099863869396920483 :=
  jointLink41.go 12
def jointLink42 : JointRun 1695749 1099835196545700381 1099846521172651791 :=
  jointHalf42.go 12
-- Link 43 of the joint scan: the three bounds of the first sum hold up to 1,732,613.
def jointHalf43 : JointRun 1714181 1099868774859295272 1099880099568626391 :=
  jointLink42.go 12
def jointLink43 : JointRun 1732613 1099767194962401856 1099778519751481860 :=
  jointHalf43.go 12
-- Link 44 of the joint scan: the three bounds of the first sum hold up to 1,769,477.
def jointHalf44 : JointRun 1751045 1099751004747467009 1099762329614109698 :=
  jointLink43.go 12
def jointLink44 : JointRun 1769477 1099682263802727311 1099693588744223639 :=
  jointHalf44.go 12
-- Link 45 of the joint scan: the three bounds of the first sum hold up to 1,806,341.
def jointHalf45 : JointRun 1787909 1099627597862387055 1099638922876357373 :=
  jointLink44.go 12
def jointLink45 : JointRun 1806341 1099609657908803695 1099620982993054664 :=
  jointHalf45.go 12
-- Link 46 of the joint scan: the three bounds of the first sum hold up to 1,843,205.
def jointHalf46 : JointRun 1824773 1099673048324424730 1099684373477016552 :=
  jointLink45.go 12
def jointLink46 : JointRun 1843205 1099729015918302395 1099740341137002832 :=
  jointHalf46.go 12
-- Link 47 of the joint scan: the three bounds of the first sum hold up to 1,880,069.
def jointHalf47 : JointRun 1861637 1099658227908912504 1099669553191829385 :=
  jointLink46.go 12
def jointLink47 : JointRun 1880069 1099737656768474083 1099748982113716650 :=
  jointHalf47.go 12
-- Link 48 of the joint scan: the three bounds of the first sum hold up to 1,916,933.
def jointHalf48 : JointRun 1898501 1099717627240948447 1099728952646660928 :=
  jointLink47.go 12
def jointLink48 : JointRun 1916933 1099818429133107731 1099829754597721754 :=
  jointHalf48.go 12
-- Link 49 of the joint scan: the three bounds of the first sum hold up to 1,953,797.
def jointHalf49 : JointRun 1935365 1099869919133796415 1099881244655433966 :=
  jointLink48.go 12
def jointLink49 : JointRun 1953797 1099851902644107469 1099863228221271759 :=
  jointHalf49.go 12
-- Link 50 of the joint scan: the three bounds of the first sum hold up to 1,958,405.
def jointLink50 : JointRun 1958405 1099866488226945155 1099877813817824966 :=
  jointLink49.go 3

end JointScan
end

section -- JointScanResult
-- The three bounds of the first sum that the joint scan proves, up to 1,958,405.


/-!
`F_1(t) = coverSum 6 420 tableWeight 1 t`. `first_sum_at_least_one` replaces `exactLink239.use`, and
`first_sum_middle_bound` has the statement of `MidScan.F_one_mid_range_upper`.
-/

namespace JointScan

/-- `F_1(t) ≥ 1` for every `t` from `6` to `1,958,405`; below the lower windows it is the lower bound. -/
theorem first_sum_at_least_one (t : ℕ) (h6 : 6 ≤ t) (ht : t ≤ 1958405) : 1 ≤ coverSum 6 420 tableWeight 1 t :=
  jointLink50.lower t h6 ht

/-- For `298 ≤ n ≤ 90000` the value `F_1(6n)` is at most `1` plus `midExcess n` in units of `10^(-4)`; it is the upper
bound of the middle range. -/
theorem first_sum_middle_bound (n : ℕ) (h1 : 298 ≤ n) (h2 : n ≤ 90000) :
    coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + (MidScan.midExcess n : ℚ) / 10 ^ 4 :=
  jointLink50.mid n h1 (by omega) (by omega)

/-- `F_1(t) ≤ 1.0013` for every `t` from `540006` to `1,958,405`; below the upper windows it is the upper bound. -/
theorem first_sum_at_most_cap (t : ℕ) (h1 : 540006 ≤ t) (ht : t ≤ 1958405) :
    coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 :=
  jointLink50.high t h1 ht

end JointScan
end

section -- MidPrimeSums
-- The prime window sums that the middle range needs, up to 90000.

/-!
Lower bounds for the sum of `1/q` over the primes `q` in `(n/8, n/2]`, for `298 ≤ n ≤ 90000`.
The range of `n` is cut into nine blocks; in each block the kernel checks one rounded-down sum.

Main theorems, all in namespace `MidPrimeSums`:

* `passes_prime (q) (h : passes q = true) : q.Prime`:
  a number that passes the trial division test `passes` is prime.
* `lowSum_le (lo k) : (lowSum lo k : ℚ) / 10 ^ 9 ≤
    ∑ q ∈ (Finset.Ioc lo (lo + k)).filter Nat.Prime, (1 : ℚ) / q`:
  the sum computed by `lowSum` is a lower bound for the true sum of prime reciprocals.
* `block_bound (a b e n) (ha : a ≤ n) (hb : n ≤ b) (hle : b / 8 ≤ a / 2)
    (h : e * 1000 * 10 ^ 9 < 22 * 10 ^ 4 * lowSum (b / 8) (a / 2 - b / 8)) : (e : ℚ) / 10 ^ 4 <
    22 / 1000 * ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℚ) / q`:
  one check by the kernel serves every `n` of a block `[a, b]`; `hle` and `h` have default proofs.
* `mid_prime_sums (n) (h1 : 298 ≤ n) (h2 : n ≤ 90000) : (midExcess n : ℚ) / 10 ^ 4 <
    22 / 1000 * ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℚ) / q`:
  `22/1000` times the prime sum beats the allowed excess `midExcess n / 10^4`.

`MidPrimeSums.midExcess` is a local copy that is meant to equal `MidScan.midExcess` (files
`MidScan*.lean`), so a user unfolds both.
-/

namespace MidPrimeSums

/-- The primes below 160. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

/-- Trial division test: `true` only for primes `q` below `25600 = 160 * 160`. -/
def passes (q : ℕ) : Bool :=
  Nat.blt 1 q && Nat.blt q 25600 &&
    smallPrimes.all fun d => Nat.blt q (d * d) || Nat.blt 0 (q % d)

/-- The sum of `10 ^ 9 / q`, rounded down, over the `q` in `(lo, lo + k]` that pass the test. -/
def lowSum (lo : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun k ih => ih + cond (passes (lo + k + 1)) (10 ^ 9 / (lo + k + 1)) 0

/-- A number that passes the trial division test is prime. -/
theorem passes_prime (q : ℕ) (h : passes q = true) : q.Prime := by
  simp only [passes, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hq
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hs : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq
  have hl : q.minFac < 160 := by nlinarith
  have hin : ∀ p < 160, p.Prime → p ∈ smallPrimes := by
    intro p hp hpp
    interval_cases p <;> first | decide | exact absurd hpp (by norm_num)
  rcases h3 _ (hin _ hl hm) with h | h
  · nlinarith
  · have := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
    omega

/-- The quotient `10 ^ 9 / q`, rounded down, scaled back is at most `1 / q`. -/
theorem round_down (q : ℕ) : ((10 ^ 9 / q : ℕ) : ℚ) / 10 ^ 9 ≤ 1 / q := by
  have h := Nat.cast_div_le (α := ℚ) (m := 10 ^ 9) (n := q)
  rw [div_le_iff₀ (by norm_num)]
  calc ((10 ^ 9 / q : ℕ) : ℚ) ≤ ((10 ^ 9 : ℕ) : ℚ) / q := h
    _ = 1 / q * 10 ^ 9 := by push_cast; ring

/-- `lowSum` is a lower bound for the sum of `1 / q` over the primes in `(lo, lo + k]`. -/
theorem lowSum_le (lo k : ℕ) :
    (lowSum lo k : ℚ) / 10 ^ 9 ≤ ∑ q ∈ (Finset.Ioc lo (lo + k)).filter Nat.Prime, (1 : ℚ) / q := by
  induction k with
  | zero => simp [lowSum]
  | succ k ih =>
    have e : lowSum lo (k + 1) = lowSum lo k + cond (passes (lo + k + 1)) (10 ^ 9 / (lo + k + 1)) 0 :=
      rfl
    rw [e, show lo + (k + 1) = (lo + k) + 1 by ring, Finset.sum_filter, Finset.sum_Ioc_succ_top (by omega)]
    rw [Finset.sum_filter] at ih
    push_cast
    rw [add_div]
    refine add_le_add ih ?_
    cases hp : passes (lo + k + 1)
    · simp only [Bool.cond_false, Nat.cast_zero, zero_div]
      split_ifs <;> positivity
    · simp only [Bool.cond_true]
      rw [if_pos (passes_prime _ hp)]
      exact_mod_cast round_down (lo + k + 1)

/-- One kernel check `h` bounds the prime sum for every `n` in the block `[a, b]`. -/
theorem block_bound (a b e n : ℕ) (ha : a ≤ n) (hb : n ≤ b) (hle : b / 8 ≤ a / 2 := by norm_num)
    (h : e * 1000 * 10 ^ 9 < 22 * 10 ^ 4 * lowSum (b / 8) (a / 2 - b / 8) := by decide +kernel) :
    (e : ℚ) / 10 ^ 4 <
      22 / 1000 * ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℚ) / q := by
  have h1 := lowSum_le (b / 8) (a / 2 - b / 8)
  rw [show b / 8 + (a / 2 - b / 8) = a / 2 by omega] at h1
  have h2 : ∑ q ∈ (Finset.Ioc (b / 8) (a / 2)).filter Nat.Prime, (1 : ℚ) / q ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℚ) / q := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => by positivity)
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hp⟩ := hq
    exact ⟨⟨by omega, by omega⟩, hp⟩
  have h3 : ((e * 1000 * 10 ^ 9 : ℕ) : ℚ) < ((22 * 10 ^ 4 * lowSum (b / 8) (a / 2 - b / 8) : ℕ) : ℚ) :=
    by exact_mod_cast h
  push_cast at h3
  have h4 : (e : ℚ) / 10 ^ 4 < 22 / 1000 * ((lowSum (b / 8) (a / 2 - b / 8) : ℚ) / 10 ^ 9) := by
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  linarith

-- The allowed excess for n in units of one ten-thousandth, as used by the prime sums of the middle range.
/-- The excess allowed for `n`, in units of `10 ^ (-4)`; a copy of `MidScan.midExcess`. -/
def midExcess (n : ℕ) : ℕ :=
  if n < 515 then 34 else if n < 817 then 35 else if n < 1552 then 25 else if n < 3104 then 17
  else if n < 6208 then 18 else if n < 11795 then 19 else if n < 23590 then 10
  else if n < 47180 then 11 else 9

-- For n from 298 to 90000 the reciprocals of the primes in the window (n/8, n/2] outweigh the allowed excess.
set_option maxHeartbeats 1000000 in
/-- For `298 ≤ n ≤ 90000`, `22/1000` times the sum of `1/q` over primes in `(n/8, n/2]`
is larger than the allowed excess. -/
def mid_prime_sums (n : ℕ) (h1 : 298 ≤ n) (h2 : n ≤ 90000) :
    (midExcess n : ℚ) / 10 ^ 4 <
      22 / 1000 * ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℚ) / q := by
  unfold midExcess
  split_ifs
  · exact block_bound 298 514 34 n (by omega) (by omega)
  · exact block_bound 515 816 35 n (by omega) (by omega)
  · exact block_bound 817 1551 25 n (by omega) (by omega)
  · exact block_bound 1552 3103 17 n (by omega) (by omega)
  · exact block_bound 3104 6207 18 n (by omega) (by omega)
  · exact block_bound 6208 11794 19 n (by omega) (by omega)
  · exact block_bound 11795 23589 10 n (by omega) (by omega)
  · exact block_bound 23590 47179 11 n (by omega) (by omega)
  · exact block_bound 47180 90000 9 n (by omega) (by omega)

end MidPrimeSums
end

section -- CoprimeSumTable
-- The table of harmonic sums over numbers coprime to 420, and the window check that reads it.


/-!
# Windows

`C(x) = ∑ 1 / j` over the `j ≤ x` prime to 420.  The band part of `F_1(t)` is `∑ c C(t / h)` over the jumps `c` at `h`,
so on a window `[a, b]` it lies between two sums that use only `C(a / h)` and `C(b / h)`.  `windowLoop` looks for the
windows itself: a window that passes makes the next one longer, one that fails makes it shorter.
-/

namespace WindowCheck
open Finset ExactScan
open GreedyCover (force force_eq)

noncomputable section

/-! ### The program -/

-- The fixed scale in which the table stores the coprime harmonic sums.
def countScale : ℕ := 1125899906842624
def M52 : ℕ := 4503599627370495
/-- the 96 numbers below 420 that are prime to 420 -/
def res : List ℕ := (List.range 420).filter fun r => Nat.beq (Nat.gcd r 420) 1
def per (m : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) (fun r _ ih acc => force (acc + countScale / (420 * m + r)) ih) l
/-- The rule of the table `T2big`: it packs `C(420 m)` for `m = 1, 2, ...` into one number, 52 bits each, by adding
the terms of one period to the value before. -/
def period_sum_table : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ X => X) (fun _ ih m v X =>
    force (per m res v) fun v => force (X + Nat.shiftLeft v (52 * (m + 1))) fun X => force (m + 1) fun m => ih m v X)
/-- `C(420 m)` for `m ≤ 480` in units of `1 / countScale`, rounded down, 52 bits each -/
def T2big : ℕ := period_sum_table 480 0 0 0
/-- The rule of the table `CNTbig`: it packs the number of `j ≤ r` prime to 420 for `r = 0, 1, ...` into one number,
9 bits each. -/
def coprime_count_table : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ X => X) (fun _ ih r c X =>
    force (c + cond (Nat.beq (Nat.gcd r 420) 1) 1 0) fun c => force (X + Nat.shiftLeft c (9 * r)) fun X =>
      force (r + 1) fun r => ih r c X)
/-- the number of `j ≤ r` prime to 420 for `r < 420`, 9 bits each -/
def CNTbig : ℕ := coprime_count_table 420 0 0 0
def st (j : ℕ) : ℕ := cond (Nat.beq (Nat.gcd j 420) 1) (countScale / j) 0

/-- the next `n` values of the running sum, 52 bits each -/
def chunk (k : ℕ → ℕ → ℕ) (x n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ acc X => k acc X) (fun _ ih i acc X =>
    force (acc + st (x + i)) fun acc => force (X + Nat.shiftLeft acc (52 * i)) fun X => force (i + 1) fun i => ih i acc X) n
-- Builds the table of coprime harmonic sums block by block and passes it on.
def buildTable (n : ℕ) : ℕ → ℕ → (List ℕ → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (List ℕ → ℕ) → ℕ) (fun _ _ k => k []) (fun _ ih x acc k =>
    chunk (fun acc X => force (x + 256) fun x => ih x acc fun l => k (X :: l)) x 256 0 acc 0) n
def look (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun c _ ih x =>
    cond (Nat.blt x 256) (Nat.land (Nat.shiftRight c (52 * x)) M52) (force (x - 256) ih)) l
def T2 (m : ℕ) : ℕ := Nat.land (Nat.shiftRight T2big (52 * m)) M52
def cntT (r : ℕ) : ℕ := Nat.land (Nat.shiftRight CNTbig (9 * r)) 511
-- A lower bound of the scaled coprime harmonic sum up to x, read from the table.
def countLow (countBlocks : List ℕ) (x : ℕ) : ℕ := cond (Nat.blt x 12800) (look countBlocks x)
  (cond (Nat.blt x 201600) (T2 (x / 420) + countScale * cntT (x % 420) / x) 0)
-- An upper bound of the scaled coprime harmonic sum up to x, read from the table.
def countHigh (countBlocks : List ℕ) (x : ℕ) : ℕ := cond (Nat.blt x 12800) (look countBlocks x + x)
  (cond (Nat.blt x 201600) (T2 (x / 420) + 420 * (x / 420) + (countScale * cntT (x % 420) + 420 * (x / 420) - 1) / (420 * (x / 420)))
    (countScale * x))
-- Adds the table values at the points t/h of a list of jumps, each times its height.
def sumCounts (f : ℕ → ℕ) (t : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun r => r) (fun e _ ih r => force (t / e.1) fun x => force (r + e.2 * f x) ih) L
-- Checks that the wanted bound holds on a whole window of values from its two ends.
def windowOk (countBlocks : List ℕ) (U L : List (ℕ × ℕ)) (K1 K2 a b : ℕ) : Bool :=
  Nat.ble (sumCounts (countHigh countBlocks) b U 0 * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + 3194000000 * a + 6000000000000))
    (sumCounts (countLow countBlocks) a L 0 * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a))
-- Moves window after window upward until the target is reached.
/-- `n` tries from the window `[a, a + w - 1]`; the answer is `1` if everything below `A` is reached -/
def windowLoop (countBlocks : List ℕ) (U L : List (ℕ × ℕ)) (K1 K2 A n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => cond (Nat.ble A a) 1 0) (fun _ ih a w =>
    force (cond (windowOk countBlocks U L K1 K2 a (a + w - 1)) 1 0) fun q =>
      cond (Nat.beq q 1) (force (a + w) fun a => force (w * 9 / 8) (ih a)) (force (w * 3 / 4) (ih a))) n
-- The upward jumps of a list of bands, each with its place and height.
/-- the jumps up `(h, c)` of a band list, and the jumps down -/
def jumpsUp (l : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ)) (fun _ _ => []) (fun e _ ih p a =>
    cond (Nat.blt a e.2) ((p, e.2 - a) :: ih (p + e.1) e.2) (ih (p + e.1) e.2)) l
-- The downward jumps of a list of bands, each with its place and height.
def jumpsDown (l : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ)) (fun p a => [(p, a)]) (fun e _ ih p a =>
    cond (Nat.blt e.2 a) ((p, a - e.2) :: ih (p + e.1) e.2) (ih (p + e.1) e.2)) l
-- The upward jumps of the bands of table 4b.
def upJumps := jumpsUp weightBands 210 0
-- The downward jumps of the bands of table 4b.
def downJumps := jumpsDown weightBands 210 0
-- The check that proves the lower bound of the first sum on a stretch of values.
def checkLow (n a w A : ℕ) : ℕ := forceL (fun P => forceL (fun N => buildTable 50 0 0 fun countBlocks =>
  windowLoop countBlocks N P 10000000 9927319 A n a w) (jumpsDown weightBands 210 0)) (jumpsUp weightBands 210 0)
-- The check that proves the upper bound of the first sum on a stretch of values.
def checkHigh (n a w A : ℕ) : ℕ := forceL (fun P => forceL (fun N => buildTable 50 0 0 fun countBlocks =>
  windowLoop countBlocks P N 9927333 10013000 A n a w) (jumpsDown weightBands 210 0)) (jumpsUp weightBands 210 0)

/-! ### The table of `C` -/

-- The term 1/j when j is coprime to 420, and zero otherwise.
def coprimeTerm (j : ℕ) : ℚ := if Nat.gcd j 420 = 1 then 1 / (j : ℚ) else 0
-- The sum of 1/j over the j up to x that are coprime to 420.
def coprimeSum (x : ℕ) : ℚ := ∑ j ∈ range (x + 1), coprimeTerm j
def rs (x : ℕ) : ℕ := ∑ j ∈ range x, st j

theorem ct_nonneg (j : ℕ) : 0 ≤ coprimeTerm j := by unfold coprimeTerm; split_ifs <;> positivity
-- The coprime harmonic sum grows with its end point.
theorem coprimeSum_mono {x y : ℕ} (h : x ≤ y) : coprimeSum x ≤ coprimeSum y :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => ct_nonneg j

theorem st_bounds (j : ℕ) : (st j : ℚ) ≤ countScale * coprimeTerm j ∧ countScale * coprimeTerm j ≤ st j + (if j = 0 then 0 else 1) := by
  unfold st coprimeTerm
  by_cases h : Nat.gcd j 420 = 1
  · have hj : 0 < j := by rcases Nat.eq_zero_or_pos j with rfl | h0; · simp at h
                          exact h0
    have hq : (0 : ℚ) < j := by exact_mod_cast hj
    rw [if_pos h, show Nat.beq (Nat.gcd j 420) 1 = true by rw [Nat.beq_eq]; exact h, cond_true, if_neg hj.ne', mul_one_div]
    constructor
    · rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self _ _
    · rw [div_le_iff₀ hq]
      have := Nat.lt_div_mul_add (a := countScale) hj
      have : countScale ≤ (countScale / j + 1) * j := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
  · rw [if_neg h, show Nat.beq (Nat.gcd j 420) 1 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h, cond_false]
    split_ifs <;> simp

theorem rs_bounds (x : ℕ) : (rs (x + 1) : ℚ) ≤ countScale * coprimeSum x ∧ countScale * coprimeSum x ≤ rs (x + 1) + x := by
  unfold rs coprimeSum
  rw [Finset.mul_sum, Nat.cast_sum]
  refine ⟨sum_le_sum fun j _ => (st_bounds j).1, (sum_le_sum fun j _ => (st_bounds j).2).trans ?_⟩
  rw [sum_add_distrib, sum_range_succ' (fun j => if j = 0 then (0 : ℚ) else 1)]
  simp

theorem land_eq (X i w : ℕ) : Nat.land (Nat.shiftRight X i) (2 ^ w - 1) = X / 2 ^ i % 2 ^ w := by
  refine (Nat.and_two_pow_sub_one_eq_mod _ w).trans ?_
  rw [show Nat.shiftRight X i = X / 2 ^ i from Nat.shiftRight_eq_div_pow _ _]

theorem chunk_eq (k : ℕ → ℕ → ℕ) (x : ℕ) : ∀ n i X, chunk k x n i (rs (x + i)) X =
    k (rs (x + i + n)) (X + ∑ j ∈ range n, rs (x + i + j + 1) * 2 ^ (52 * (i + j))) := by
  intro n
  induction n with
  | zero => intro i X; simp [chunk]
  | succ n ih =>
    intro i X
    have e : chunk k x (n + 1) i (rs (x + i)) X = force (rs (x + i) + st (x + i)) fun acc =>
      force (X + Nat.shiftLeft acc (52 * i)) fun X => force (i + 1) fun i => chunk k x n i acc X := rfl
    have e2 : rs (x + i) + st (x + i) = rs (x + (i + 1)) := (sum_range_succ _ _).symm
    rw [e, force_eq, force_eq, force_eq, e2, ih, sum_range_succ', show Nat.shiftLeft (rs (x + (i + 1))) (52 * i) =
      rs (x + (i + 1)) * 2 ^ (52 * i) from Nat.shiftLeft_eq _ _]
    have h : ∑ j ∈ range n, rs (x + (i + 1) + j + 1) * 2 ^ (52 * (i + 1 + j)) =
        ∑ j ∈ range n, rs (x + i + (j + 1) + 1) * 2 ^ (52 * (i + (j + 1))) := sum_congr rfl fun j _ => by
      rw [show x + (i + 1) + j + 1 = x + i + (j + 1) + 1 by ring, show i + 1 + j = i + (j + 1) by ring]
    rw [h, add_zero, add_zero, show x + (i + 1) + n = x + i + (n + 1) by ring, show x + i + 1 = x + (i + 1) by ring,
      add_assoc X, add_comm (rs _ * _)]

/-- 256 fields as one number -/
def fs (x : ℕ) : ℕ := ∑ j ∈ range 256, rs (x + j + 1) * 2 ^ (52 * j)
-- The list of table blocks of 256 entries each.
def countBlocks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => fs x :: countBlocks n (x + 256)

-- Building the table gives the list of its blocks.
theorem buildTable_eq : ∀ n x k, buildTable n x (rs x) k = k (countBlocks n x) := by
  intro n
  induction n with
  | zero => intro x k; rfl
  | succ n ih =>
    intro x k
    have e : buildTable (n + 1) x (rs x) k = chunk (fun acc X => force (x + 256) fun x => buildTable n x acc fun l => k (X :: l))
      x 256 0 (rs (x + 0)) 0 := rfl
    rw [e, chunk_eq, force_eq, add_zero, ih, countBlocks]
    unfold fs
    simp only [zero_add]

def perOk (k : ℕ) : Bool := (List.range 120).all fun i => Nat.beq (per (120 * k + i) res (T2 (120 * k + i))) (T2 (120 * k + i + 1))
def cntOk : Bool := Nat.beq (cntT 0) 0 && (List.range 419).all fun r =>
  Nat.beq (cntT (r + 1)) (cntT r + cond (Nat.beq (Nat.gcd (r + 1) 420) 1) 1 0)

def perOk0 : perOk 0 = true := by decide +kernel
def perOk1 : perOk 1 = true := by decide +kernel
def perOk2 : perOk 2 = true := by decide +kernel
def perOk3 : perOk 3 = true := by decide +kernel
theorem perOk_all : ∀ k < 4, perOk k = true
  | 0, _ => perOk0
  | 1, _ => perOk1
  | 2, _ => perOk2
  | 3, _ => perOk3

def cntOk_true : cntOk = true := by decide +kernel
def T2_zero : T2 0 = 0 := by decide +kernel

theorem per_eq (m : ℕ) : ∀ l acc, per m l acc = acc + (l.map fun r => countScale / (420 * m + r)).sum := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons r l ih =>
    intro acc
    have e : per m (r :: l) acc = force (acc + countScale / (420 * m + r)) (per m l) := rfl
    rw [e, force_eq, ih, List.map_cons, List.sum_cons, add_assoc]

theorem gcd_per (m r : ℕ) : Nat.gcd (420 * m + r) 420 = Nat.gcd r 420 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod, ← Nat.gcd_rec, Nat.gcd_comm]

theorem list_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem res_sum (m : ℕ) : (res.map fun r => countScale / (420 * m + r)).sum = ∑ r ∈ range 420, st (420 * m + r) := by
  have h : ∀ l : List ℕ, ((l.filter fun r => Nat.beq (Nat.gcd r 420) 1).map fun r => countScale / (420 * m + r)).sum =
      (l.map fun r => st (420 * m + r)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      have e : st (420 * m + r) = cond (Nat.beq (Nat.gcd r 420) 1) (countScale / (420 * m + r)) 0 := by unfold st; rw [gcd_per]
      rw [List.map_cons, List.sum_cons, e, ← ih]
      cases hb : Nat.beq (Nat.gcd r 420) 1 <;> simp [hb]
  unfold res
  rw [h, list_range]

/-- `st (420 m) = 0`, so the sum below `420 m` is also the sum up to `420 m` -/
theorem T2_eq : ∀ m ≤ 480, T2 m = rs (420 * m) := by
  intro m
  induction m with
  | zero => intro _; rw [T2_zero]; rfl
  | succ m ih =>
    intro h
    have h1 := List.all_eq_true.1 (perOk_all (m / 120) (by omega)) (m % 120) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [Nat.beq_eq, Nat.div_add_mod, per_eq, res_sum, ih (by omega)] at h1
    rw [← h1]
    unfold rs
    rw [show 420 * (m + 1) = 420 * m + 420 by ring, sum_range_add]

-- A 52-bit word of any packed number is below `2 ^ 52`. Stated for a variable `B`, so that `T2big` is not unfolded.
theorem packed_word_lt (B k : ℕ) : Nat.land (Nat.shiftRight B k) M52 < 2 ^ 52 :=
  (land_eq B k 52).trans_lt (Nat.mod_lt _ (by positivity))

-- Every entry of the table of sums is below `2 ^ 52`.
theorem T2_lt (m : ℕ) : T2 m < 2 ^ 52 := packed_word_lt _ _

theorem rs_top : rs 12800 < 2 ^ 52 := by
  have h : rs 12800 ≤ rs (420 * 31) := sum_le_sum_of_subset (range_mono (by norm_num))
  rw [← T2_eq 31 (by norm_num)] at h
  exact h.trans_lt (T2_lt 31)

theorem rs_lt (x : ℕ) (h : x ≤ 12800) : rs x < 2 ^ 52 :=
  lt_of_le_of_lt (sum_le_sum_of_subset (range_mono h)) rs_top

theorem look_eq : ∀ n x y, y < 256 * n → x + 256 * n ≤ 12800 → look (countBlocks n x) y = rs (x + y + 1) := by
  intro n
  induction n with
  | zero => intro x y h _; omega
  | succ n ih =>
    intro x y h hx
    rw [countBlocks]
    have e : ∀ c l, look (c :: l) y =
      cond (Nat.blt y 256) (Nat.land (Nat.shiftRight c (52 * y)) M52) (force (y - 256) (look l)) := fun _ _ => rfl
    rw [e]
    rcases Nat.lt_or_ge y 256 with hy | hy
    · rw [show Nat.blt y 256 = true by rwa [Nat.blt_eq], cond_true]
      refine (land_eq _ _ 52).trans ?_
      -- fields after the 256 are zero, so the bound on `rs` is needed only here
      have := digit (2 ^ 52) 256 (fun j => if j < 256 then rs (x + j + 1) else 0)
        (fun j => by split_ifs with hj; exacts [rs_lt _ (by omega), by positivity]) y hy
      have hs : fs x = ∑ j ∈ range 256, (if j < 256 then rs (x + j + 1) else 0) * (2 ^ 52) ^ j :=
        sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj), pow_mul]
      rw [hs, pow_mul, this, if_pos hy]
    · rw [show Nat.blt y 256 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, cond_false, force_eq,
        ih _ _ (by omega) (by omega), show x + 256 + (y - 256) + 1 = x + y + 1 by omega]

def cn (r : ℕ) : ℕ := ∑ j ∈ range (r + 1), if Nat.gcd j 420 = 1 then 1 else 0

theorem cntT_eq (r : ℕ) (h : r < 420) : cntT r = cn r := by
  have hc := cntOk_true
  unfold cntOk at hc
  rw [Bool.and_eq_true, Nat.beq_eq] at hc
  induction r with
  | zero => rw [hc.1]; decide
  | succ r ih =>
    have h1 := List.all_eq_true.1 hc.2 r (List.mem_range.2 (by omega))
    rw [Nat.beq_eq] at h1
    rw [h1, ih (by omega), show cn (r + 1) = cn r + if Nat.gcd (r + 1) 420 = 1 then 1 else 0 from sum_range_succ _ _]
    by_cases hg : Nat.gcd (r + 1) 420 = 1 <;> simp [hg, Bool.cond_eq_ite, Nat.beq_eq]

theorem cn_eq (r : ℕ) : (cn r : ℚ) = ∑ j ∈ range (r + 1), if Nat.gcd j 420 = 1 then (1 : ℚ) else 0 := by
  unfold cn; push_cast; rfl

theorem Cc_per (m r : ℕ) (hm : 1 ≤ m) : (cn r : ℚ) / ((420 * m + r : ℕ) : ℚ) ≤ coprimeSum (420 * m + r) - coprimeSum (420 * m) ∧
    coprimeSum (420 * m + r) - coprimeSum (420 * m) ≤ (cn r : ℚ) / ((420 * m : ℕ) : ℚ) := by
  have h0 : coprimeTerm (420 * m) = 0 := by
    unfold coprimeTerm; rw [if_neg]; have := gcd_per m 0; rw [add_zero] at this; rw [this]; decide
  have e : coprimeSum (420 * m + r) - coprimeSum (420 * m) = ∑ j ∈ range (r + 1), coprimeTerm (420 * m + j) := by
    unfold coprimeSum
    rw [add_assoc, sum_range_add, sum_range_succ _ (420 * m), h0]; ring
  rw [e, cn_eq, sum_div, sum_div]
  have hp : (0 : ℚ) < ((420 * m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 420 * m)
  constructor <;> refine sum_le_sum fun j hj => ?_ <;> unfold coprimeTerm <;> simp only [gcd_per] <;> split_ifs <;> try simp
  · have hj := mem_range.1 hj
    have h1 : ((420 * m : ℕ) : ℚ) ≤ ((420 * m + j : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 : ((420 * m + j : ℕ) : ℚ) ≤ ((420 * m + r : ℕ) : ℚ) := by exact_mod_cast (by omega)
    have := one_div_le_one_div_of_le (hp.trans_le h1) h2
    simpa using this
  · have h1 : ((420 * m : ℕ) : ℚ) ≤ ((420 * m + j : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right _ _
    have := one_div_le_one_div_of_le hp h1
    simpa using this

theorem rs_420 (m : ℕ) : rs (420 * m + 1) = rs (420 * m) := by
  have h0 : st (420 * m) = 0 := by
    have := gcd_per m 0
    rw [add_zero] at this
    unfold st; rw [this]; rfl
  unfold rs; rw [sum_range_succ, h0, add_zero]

theorem blt_cond (x n A B : ℕ) : cond (Nat.blt x n) A B = if x < n then A else B := by
  by_cases h : x < n
  · rw [if_pos h, show Nat.blt x n = true by rwa [Nat.blt_eq]]; rfl
  · rw [if_neg h, show Nat.blt x n = false by rwa [Bool.eq_false_iff, ne_eq, Nat.blt_eq]]; rfl

-- The low table value is at most the scaled coprime harmonic sum.
theorem countLow_le (x : ℕ) : (countLow (countBlocks 50 0) x : ℚ) ≤ countScale * coprimeSum x := by
  unfold countLow
  rw [blt_cond, blt_cond]
  have hS : (0 : ℚ) < countScale := by norm_num [countScale]
  split_ifs with h1 h2
  · rw [look_eq 50 0 x (by omega) (by omega), zero_add]; exact (rs_bounds x).1
  · have hx := Nat.div_add_mod x 420
    have b := (Cc_per (x / 420) (x % 420) (by omega)).1
    have c := (rs_bounds (420 * (x / 420))).1
    rw [hx] at b
    rw [rs_420] at c
    rw [T2_eq _ (by omega), cntT_eq _ (Nat.mod_lt _ (by norm_num))]
    have hq : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
    have d : ((countScale * cn (x % 420) / x : ℕ) : ℚ) ≤ countScale * ((cn (x % 420) : ℚ) / x) := by
      rw [mul_div_assoc', le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self _ _
    have := mul_le_mul_of_nonneg_left b hS.le
    push_cast at d ⊢
    linarith
  · have : 0 ≤ coprimeSum x := sum_nonneg fun j _ => ct_nonneg j
    simp only [Nat.cast_zero]; positivity

-- The high table value is at least the scaled coprime harmonic sum.
theorem le_countHigh (x : ℕ) : countScale * coprimeSum x ≤ (countHigh (countBlocks 50 0) x : ℚ) := by
  unfold countHigh
  rw [blt_cond, blt_cond]
  have hS : (0 : ℚ) < countScale := by norm_num [countScale]
  split_ifs with h1 h2
  · rw [look_eq 50 0 x (by omega) (by omega), zero_add]; push_cast; exact (rs_bounds x).2
  · have hx := Nat.div_add_mod x 420
    have hm : 0 < 420 * (x / 420) := by omega
    have b := (Cc_per (x / 420) (x % 420) (by omega)).2
    have c := (rs_bounds (420 * (x / 420))).2
    rw [hx] at b
    rw [rs_420] at c
    rw [T2_eq _ (by omega), cntT_eq _ (Nat.mod_lt _ (by norm_num))]
    generalize 420 * (x / 420) = q at *
    have hq : (0 : ℚ) < q := by exact_mod_cast hm
    have d : countScale * ((cn (x % 420) : ℚ) / q) ≤ (((countScale * cn (x % 420) + q - 1) / q : ℕ) : ℚ) := by
      rw [mul_div_assoc', div_le_iff₀ hq]
      have h3 := Nat.div_add_mod (countScale * cn (x % 420) + q - 1) q
      have h4 := Nat.mod_lt (countScale * cn (x % 420) + q - 1) hm
      have h5 : countScale * cn (x % 420) ≤ q * ((countScale * cn (x % 420) + q - 1) / q) := by omega
      exact_mod_cast h5.trans (Nat.le_of_eq (Nat.mul_comm _ _))
    have := mul_le_mul_of_nonneg_left b hS.le
    push_cast at d ⊢
    linarith
  · have h3 : coprimeSum x ≤ x := by
      have h4 : coprimeSum x ≤ ∑ j ∈ range (x + 1), if j = 0 then (0 : ℚ) else 1 := sum_le_sum fun j _ => by
        unfold coprimeTerm
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · rw [if_neg hj.ne']
          have : (1 : ℚ) ≤ j := by exact_mod_cast hj
          split_ifs
          · rw [div_le_one (by linarith)]; exact this
          · norm_num
      rw [sum_range_succ'] at h4
      simpa using h4
    push_cast
    exact mul_le_mul_of_nonneg_left h3 hS.le

end
end WindowCheck
end

section -- SharpTailLemma
-- The general lemma for the sharp tail of a periodic weighted sum.

/-!
The tools for the tail of a coverage sum `coverSum` (WeightedSum): the log series, Abel summation and the two block bounds,
the weights of one step, and the rational logarithms and constants of the final numeric check.
All names are in `namespace SharpTail`.
-/

namespace SharpTail

open Finset

/-! ### logs: `log ((1+y)/(1-y))` by its odd series, two-sided -/

-- The two logarithm series add up to twice their odd terms.
theorem odd_series (y : ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M), (y ^ (i + 1) / (i + 1) - (-y) ^ (i + 1) / (i + 1)) =
      2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h1 : (-y) ^ (2 * M + 1) = -y ^ (2 * M + 1) := Odd.neg_pow ⟨M, rfl⟩ y
    have h2 : (-y) ^ (2 * M + 1 + 1) = y ^ (2 * M + 1 + 1) := Even.neg_pow ⟨M + 1, by ring⟩ y
    rw [h1, h2]
    push_cast
    ring

-- The error of the cut series for the logarithm of (1+y)/(1-y).
theorem log_ratio_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (M : ℕ) :
    |Real.log ((1 + y) / (1 - y)) - 2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1)| ≤
      2 * y ^ (2 * M + 1) / (1 - y) := by
  have hya : |y| = y := abs_of_nonneg hy0
  have h1 := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [hya]; exact hy1) (2 * M)
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg, hya]; exact hy1) (2 * M)
  rw [abs_neg, hya] at h2
  rw [hya] at h1
  have e : Real.log ((1 + y) / (1 - y)) = Real.log (1 - -y) - Real.log (1 - y) := by
    rw [← Real.log_div (by linarith) (by linarith)]; congr 1; ring
  have hs := odd_series y M
  rw [Finset.sum_sub_distrib] at hs
  rw [e]
  have key : Real.log (1 - -y) - Real.log (1 - y) - 2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1) =
      ((∑ i ∈ range (2 * M), (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y)) -
      ((∑ i ∈ range (2 * M), y ^ (i + 1) / (i + 1)) + Real.log (1 - y)) := by
    rw [← hs]; ring
  rw [key]
  have hpos : 0 < 1 - y := by linarith
  have : 2 * y ^ (2 * M + 1) / (1 - y) = y ^ (2 * M + 1) / (1 - y) + y ^ (2 * M + 1) / (1 - y) := by ring
  rw [this]
  calc _ ≤ |(∑ i ∈ range (2 * M), (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y)| +
      |(∑ i ∈ range (2 * M), y ^ (i + 1) / (i + 1)) + Real.log (1 - y)| := abs_sub _ _
    _ ≤ _ := add_le_add h2 h1

/-- Abel summation, general weights. -/
theorem abelA (a w : ℕ → ℝ) (K : ℕ) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, a k * w k =
      (∑ j ∈ range N, a (j + 1)) * w (N + 1) - (∑ j ∈ range K, a (j + 1)) * w (K + 1) +
      ∑ k ∈ Ioc K N, (∑ j ∈ range k, a (j + 1)) * (w k - w (k + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, Finset.sum_Ioc_succ_top hN, ih, Finset.sum_range_succ]
    ring

/-- eta: `log ((k+1/2)/(k-1/2)) - 1/k` is between `0` and `1/(8 k^3)`. -/
theorem eta_bound (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k ∧
    Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k ≤ 1 / (8 * (k : ℝ) ^ 3) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hy0 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
  have hy1 : 1 / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h := log_ratio_bound (1 / (2 * k)) hy0 hy1 2
  have e : (1 + 1 / (2 * (k : ℝ))) / (1 - 1 / (2 * k)) = ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by
    field_simp
  rw [e, Real.log_div (by linarith) (by linarith)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hy : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set y := 1 / (2 * (k : ℝ)) with hydef
  have hyk : 1 / (k : ℝ) = 2 * y := by rw [hydef]; field_simp
  have hk3 : 1 / (8 * (k : ℝ) ^ 3) = y ^ 3 := by rw [hydef]; field_simp; ring
  have hk3' : 1 / (k : ℝ) ^ 3 ≥ 0 := by positivity
  rw [hyk, hk3]
  have hy2 : 0 ≤ y := hy0
  have herr : 2 * y ^ (2 * 2 + 1) / (1 - y) ≤ y ^ 3 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    have : y ^ (2 * 2 + 1) = y ^ 3 * y ^ 2 := by ring
    rw [this]
    have h2 : y ^ 2 ≤ 1 / 16 := by nlinarith
    have h3 : 0 ≤ y ^ 3 := by positivity
    nlinarith [mul_nonneg h3 hy2]
  have hl := (abs_le.1 h)
  norm_num at hl herr
  constructor
  · have : 0 ≤ y ^ 3 := by positivity
    nlinarith [hl.1, hl.2]
  · nlinarith [hl.1, hl.2]

theorem tele (f : ℕ → ℝ) (K : ℕ) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, (f k - f (k + 1)) = f (K + 1) - f (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [Finset.sum_Ioc_succ_top hN, ih]; ring

theorem cube_sum (K : ℕ) (hK : 1 ≤ K) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / (2 * K * (K + 1)) - 1 / (2 * N * (N + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hK hN
    push_cast
    have hNp : (0 : ℝ) < N := by linarith
    have e : 1 / (2 * (N : ℝ) * (N + 1)) - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) =
        1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
      field_simp; ring
    have h2 : (1 : ℝ) / ((N : ℝ) + 1) ^ 3 ≤ 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

theorem harm_half (K : ℕ) (hK : 1 ≤ K) : ∀ N, K ≤ N →
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 / (16 * (K : ℝ) * (K + 1)) ∧
      ∑ k ∈ Ioc K N, (1 : ℝ) / k = Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2) - e := by
  intro N hN
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k), ?_, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro k hk
    rw [Finset.mem_Ioc] at hk
    exact (eta_bound k (by omega)).1
  · calc _ ≤ ∑ k ∈ Ioc K N, (1 / 8) * ((1 : ℝ) / (k : ℝ) ^ 3) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ioc] at hk
          have := (eta_bound k (by omega)).2
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          calc _ ≤ _ := this
            _ = _ := by field_simp
      _ = (1 / 8) * ∑ k ∈ Ioc K N, (1 : ℝ) / (k : ℝ) ^ 3 := by rw [Finset.mul_sum]
      _ ≤ (1 / 8) * (1 / (2 * K * (K + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have := cube_sum K hK N hN
          have : (0 : ℝ) ≤ 1 / (2 * (N : ℝ) * (N + 1)) := by positivity
          linarith
      _ = _ := by field_simp; ring
  · have htel : ∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
        Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2) := by
      have := tele (fun k => - Real.log ((k : ℝ) - 1 / 2)) K N hN
      try simp only [] at this
      have e2 : ∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
          ∑ k ∈ Ioc K N, (-Real.log (((k : ℕ) : ℝ) - 1 / 2) - -Real.log ((((k + 1 : ℕ)) : ℝ) - 1 / 2)) := by
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        rw [show (k : ℝ) + 1 - 1 / 2 = k + 1 / 2 by ring]
        ring
      rw [e2, this]
      push_cast
      rw [show (K : ℝ) + 1 - 1 / 2 = K + 1 / 2 by ring, show (N : ℝ) + 1 - 1 / 2 = N + 1 / 2 by ring]
      ring
    rw [Finset.sum_sub_distrib, htel]
    ring

/-- the block estimate: `D` has mean `c`, running sums `S x = ∑_{j<x} (D (j+1) - c)` lie within `B` of `m`,
and the running sums of `S (j+1) - m` within `R` of `0`. -/
theorem block_A (D : ℕ → ℝ) (c m B R : ℝ)
    (hB : ∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R)
    (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) :
    |∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - ((∑ j ∈ range K, (D (j + 1) - c)) - m) / (K + 1))|
      ≤ |c| / (16 * (K : ℝ) * (K + 1)) + 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2))
        + B / ((N : ℝ) + 1) + R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
  set S : ℕ → ℝ := fun x => ∑ j ∈ range x, (D (j + 1) - c) with hS
  set Rr : ℕ → ℝ := fun x => ∑ j ∈ range x, (S (j + 1) - m) with hRr
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  -- split
  have hsplit : ∑ k ∈ Ioc K N, D k / k =
      c * ∑ k ∈ Ioc K N, (1 : ℝ) / k + ∑ k ∈ Ioc K N, (D k - c) * (1 / (k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  have h1 := abelA (fun k => D k - c) (fun k => 1 / (k : ℝ)) K N hKN
  try simp only [] at h1
  have h1' : ∑ k ∈ Ioc K N, (D k - c) * (1 / (k : ℝ)) =
      S N * (1 / (((N + 1 : ℕ)) : ℝ)) - S K * (1 / (((K + 1 : ℕ)) : ℝ)) +
      ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) := h1
  -- shift by m
  have h2 : ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) =
      m * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) +
      ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) := by
    have ht := tele (fun k => 1 / (k : ℝ)) K N hKN
    try simp only [] at ht
    push_cast at ht
    have : ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) =
        m * ∑ k ∈ Ioc K N, (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) +
        ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      push_cast
      field_simp
      ring
    rw [this]
    push_cast at ht ⊢
    rw [show ∑ k ∈ Ioc K N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1) from ht]
  have h3 := abelA (fun k => S k - m) (fun k => 1 / ((k : ℝ) * (k + 1))) K N hKN
  try simp only [] at h3
  have h3' : ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) =
      Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := h3
  -- bound on the last sum
  have hlast : |∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))|
      ≤ R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
    have hw : ∀ k ∈ Ioc K N, 0 ≤ (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      push_cast
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have ht := tele (fun k => 1 / ((k : ℝ) * (k + 1))) K N hKN
    try simp only [] at ht
    calc _ ≤ ∑ k ∈ Ioc K N, |Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ioc K N, R * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul, abs_of_nonneg (hw k hk)]
          exact mul_le_mul_of_nonneg_right (hR k) (hw k hk)
      _ = R * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) - 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) := by
          rw [← Finset.mul_sum, ht]
      _ ≤ R * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 2))) := by
          apply mul_le_mul_of_nonneg_left _ hR0
          push_cast
          have : (0 : ℝ) ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by positivity
          have e : (K : ℝ) + 1 + 1 = (K : ℝ) + 2 := by ring
          rw [e]; linarith
      _ = _ := by ring
  obtain ⟨e, he0, he1, hH⟩ := harm_half K hK N hKN
  -- assemble
  have hmain : ∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (S K - m) / (K + 1)) = - c * e + ((S N - m) / ((N : ℝ) + 1)
        + (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))) := by
    rw [hsplit, h1', h2, h3', hH]
    push_cast
    field_simp
    ring
  rw [hmain]
  have hb1 : |c * e| ≤ |c| / (16 * (K : ℝ) * (K + 1)) := by
    rw [abs_mul, abs_of_nonneg he0]
    calc |c| * e ≤ |c| * (1 / (16 * (K : ℝ) * (K + 1))) := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
      _ = _ := by ring
  have hb2 : |(S N - m) / ((N : ℝ) + 1)| ≤ B / ((N : ℝ) + 1) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    exact div_le_div_of_nonneg_right (hB N) (by positivity)
  have hb3 : |Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)))| ≤ R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)))]
    push_cast
    calc |Rr N| * (1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1))) ≤ R * (1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1))) :=
          mul_le_mul_of_nonneg_right (hR N) (by positivity)
      _ = _ := by rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]; ring
  have hb4 : |Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)))| ≤ R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)))]
    push_cast
    calc |Rr K| * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 1 + 1))) ≤ R * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 1 + 1))) :=
          mul_le_mul_of_nonneg_right (hR K) (by positivity)
      _ = _ := by rw [show (K : ℝ) + 1 + 1 = (K : ℝ) + 2 by ring]; ring
  have t1 := abs_add_le (-c * e) ((S N - m) / ((N : ℝ) + 1) + (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))))
  have t2 := abs_add_le ((S N - m) / ((N : ℝ) + 1)) (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))
  have t3 := abs_add_le (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))))
      (∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))
  have t4 := abs_sub (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))))
      (Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))))
  have hnc : |-c * e| = |c * e| := by rw [neg_mul, abs_neg]
  rw [hnc] at t1
  have e2 : 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) = R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) + R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by ring
  rw [e2]
  linarith

-- The estimate of one block of a periodic weighted sum in terms of the step h.
/-- block estimate in terms of `t`, `h`, `K = ⌊t/h⌋`, `a = h/t`. -/
theorem block_estimate (D : ℕ → ℝ) (c m B R : ℝ)
    (hB : ∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R)
    (h t : ℕ) (hh : 1 ≤ h) (ht : 4 * h ≤ t) (N : ℕ) (hN : t / h ≤ N) :
    |-(∑ k ∈ Ioc (t / h) N, D k / k) - (-c * Real.log ((N : ℝ) + 1 / 2) + c * Real.log t - c * Real.log h)|
      ≤ ((h : ℝ) / t) * (|c| / 2 + B) + ((h : ℝ) / t) ^ 2 * (3 * |c| / 8 + 2 * R)
        + B / ((N : ℝ) + 1) + R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  set K := t / h with hKdef
  have hK4 : 4 ≤ K := by
    rw [hKdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hA := block_A D c m B R hB hR K N (by omega) hN
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have htr : (4 : ℝ) * h ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  have hK1 : (K : ℝ) * h ≤ t := by exact_mod_cast Nat.div_mul_le_self t h
  have hK2 : (t : ℝ) < ((K : ℝ) + 1) * h := by
    have := Nat.lt_div_mul_add (a := t) (b := h) (by omega)
    have h' : (t : ℝ) < (K : ℝ) * h + h := by exact_mod_cast this
    linarith
  set a : ℝ := (h : ℝ) / t with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 4 := by
    rw [hadef, div_le_iff₀ htp]; linarith
  have haK1 : a * K ≤ 1 := by
    rw [hadef, div_mul_eq_mul_div, div_le_one htp]; linarith
  have haK2 : 1 < a * (K + 1) := by
    rw [hadef, div_mul_eq_mul_div, one_lt_div htp]; linarith
  set δ : ℝ := ((K : ℝ) + 1 / 2) * a - 1 with hδ
  have hδ1 : |δ| ≤ a / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hδ2 : |δ| ≤ 1 / 8 := by linarith
  have hδ3 : |δ| < 1 := by linarith
  have hlog : Real.log ((K : ℝ) + 1 / 2) - Real.log t + Real.log h = Real.log (1 + δ) := by
    rw [← Real.log_div (by positivity) htp.ne', ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    rw [hδ, hadef]; field_simp; ring
  have hT := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; exact hδ3) 1
  simp only [Finset.sum_range_one, abs_neg] at hT
  have e1 : (1 : ℝ) - -δ = 1 + δ := by ring
  rw [e1] at hT
  have hδsq : |δ| ^ 2 / (1 - |δ|) ≤ 2 / 7 * a ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h0 := abs_nonneg δ
    have h1 : |δ| ^ 2 ≤ a ^ 2 / 4 := by nlinarith
    nlinarith [mul_nonneg h0 h0]
  have hKp : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hinv1 : 1 / ((K : ℝ) + 1) ≤ a := by
    rw [div_le_iff₀ hKp]; nlinarith
  have hSK := hB K
  set SK := ∑ j ∈ range K, (D (j + 1) - c) with hSKdef
  have hfirst : |(SK - m) / ((K : ℝ) + 1)| ≤ B * a := by
    rw [abs_div, abs_of_pos hKp, div_eq_mul_one_div]
    exact mul_le_mul hSK hinv1 (by positivity) hB0
  have hsq : 1 < a ^ 2 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) := by
    have := one_lt_pow₀ haK2 (show (2 : ℕ) ≠ 0 by norm_num)
    have e : (a * ((K : ℝ) + 1)) ^ 2 = a ^ 2 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) := by ring
    linarith
  have hK5 : 1 / (16 * (K : ℝ) * (K + 1)) ≤ 5 / 64 * a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (4 : ℝ) / 5 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) ≤ (K : ℝ) * ((K : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right (show (4 : ℝ) / 5 * ((K : ℝ) + 1) ≤ K by linarith) hKp.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have e : 5 / 64 * a ^ 2 * (16 * (K : ℝ) * (K + 1)) = 5 / 4 * (a ^ 2 * ((K : ℝ) * ((K : ℝ) + 1))) := by ring
    rw [e]
    linarith
  have hK6 : 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hKp.le
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    linarith
  have hcl : 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ 2 * R * a ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK6 (by positivity)
  have hcc : |c| / (16 * (K : ℝ) * (K + 1)) ≤ |c| * (5 / 64 * a ^ 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK5 (abs_nonneg _)
  have hT' : |Real.log (1 + δ) - δ| ≤ 2 / 7 * a ^ 2 := by
    have e2 : Real.log (1 + δ) - δ = -δ + Real.log (1 + δ) := by ring
    rw [e2]
    have e3 : (-δ) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) = -δ := by norm_num
    rw [e3] at hT
    have e4 : |-δ| ^ (1 + 1) = |δ| ^ 2 := by rw [abs_neg]
    linarith
  have hcd : |c * (δ + (Real.log (1 + δ) - δ))| ≤ |c| * (a / 2 + 2 / 7 * a ^ 2) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |δ + (Real.log (1 + δ) - δ)| ≤ |δ| + |Real.log (1 + δ) - δ| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hid : -(∑ k ∈ Ioc K N, D k / k) - (-c * Real.log ((N : ℝ) + 1 / 2) + c * Real.log t - c * Real.log h)
      = c * (δ + (Real.log (1 + δ) - δ)) + (SK - m) / ((K : ℝ) + 1)
        - (∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (SK - m) / (K + 1))) := by
    have e5 : Real.log ((K : ℝ) + 1 / 2) = Real.log (1 + δ) + Real.log t - Real.log h := by linarith
    rw [e5]; ring
  rw [hid]
  have u1 := abs_sub (c * (δ + (Real.log (1 + δ) - δ)) + (SK - m) / ((K : ℝ) + 1))
    (∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (SK - m) / (K + 1)))
  have u2 := abs_add_le (c * (δ + (Real.log (1 + δ) - δ))) ((SK - m) / ((K : ℝ) + 1))
  have e6 : |c| * (a / 2 + 2 / 7 * a ^ 2) = a * (|c| / 2) + a ^ 2 * (2 / 7 * |c|) := by ring
  have e7 : |c| * (5 / 64 * a ^ 2) = a ^ 2 * (5 / 64 * |c|) := by ring
  have e8 : B * a = a * B := by ring
  have e9 : 2 * R * a ^ 2 = a ^ 2 * (2 * R) := by ring
  have e10 : a * (|c| / 2 + B) + a ^ 2 * (3 * |c| / 8 + 2 * R) =
      a * (|c| / 2) + a * B + a ^ 2 * (3 / 8 * |c|) + a ^ 2 * (2 * R) := by ring
  have hc0 := abs_nonneg c
  have hmono : a ^ 2 * (2 / 7 * |c|) + a ^ 2 * (5 / 64 * |c|) ≤ a ^ 2 * (3 / 8 * |c|) := by
    have : 0 ≤ a ^ 2 * |c| := by positivity
    linarith
  linarith

theorem Icc_one_eq_Ioc (x : ℕ) : Finset.Icc 1 x = Finset.Ioc 0 x := by
  ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- The sum over the steps `h ∈ H`. `D h k` is the step-`h` weight at `k`, `c h` its mean, `m h`, `B h`, `R h` the
centred running-sum bounds of `block_A`.  Conclusion: `∑_h ∑_{k ≤ t/h} D h k / k` is within
`E1/t + E2/t²` of `-∑ c_h log h`, where `E1 = ∑ h (B_h + |c_h|/2)`, `E2 = ∑ h² (3|c_h|/8 + 2 R_h)`. -/
theorem sharp_sum (H : Finset ℕ) (D : ℕ → ℕ → ℝ) (c m B R : ℕ → ℝ)
    (hh : ∀ h ∈ H, 1 ≤ h)
    (hB : ∀ h ∈ H, ∀ x, |(∑ j ∈ range x, (D h (j + 1) - c h)) - m h| ≤ B h)
    (hR : ∀ h ∈ H, ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D h (i + 1) - c h)) - m h)| ≤ R h)
    (hD : ∀ k, ∑ h ∈ H, D h k = 0) (hc : ∑ h ∈ H, c h = 0)
    (t : ℕ) (ht0 : 0 < t) (ht : ∀ h ∈ H, 4 * h ≤ t) :
    |(∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h| ≤
      (∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t +
        (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2 := by
  have hB0 : ∀ h ∈ H, 0 ≤ B h := fun h hh' => le_trans (abs_nonneg _) (hB h hh' 0)
  have hR0 : ∀ h ∈ H, 0 ≤ R h := fun h hh' => le_trans (abs_nonneg _) (hR h hh' 0)
  have htle : ∀ h ∈ H, t / h ≤ t := fun h hh' => Nat.div_le_self t h
  -- the finite-N inequality
  have key : ∀ N : ℕ, t ≤ N →
      |(∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h| ≤
        ((∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t +
          (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2) +
        ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / ((N : ℝ) + 1) := by
    intro N hN
    have hsplit : ∀ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k =
        ∑ k ∈ Ioc 0 N, D h k / k - ∑ k ∈ Ioc (t / h) N, D h k / k := by
      intro h hh'
      rw [Icc_one_eq_Ioc, eq_sub_iff_add_eq,
        Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (le_trans (htle h hh') hN)]
    have hzero : ∑ h ∈ H, ∑ k ∈ Ioc 0 N, D h k / k = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.sum_div, hD k, zero_div]
    set Y : ℕ → ℝ := fun h => -(∑ k ∈ Ioc (t / h) N, D h k / k) -
      (-c h * Real.log ((N : ℝ) + 1 / 2) + c h * Real.log t - c h * Real.log h) with hY
    have hsumY : (∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h =
        ∑ h ∈ H, Y h := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hzero]
      simp only [hY, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        neg_mul, ← Finset.sum_mul, hc]
      ring
    rw [hsumY]
    have hbd : ∀ h ∈ H, |Y h| ≤ ((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h / ((N : ℝ) + 1) + R h / (((N : ℝ) + 1) * ((N : ℝ) + 2))) := by
      intro h hh'
      have := block_estimate (D h) (c h) (m h) (B h) (R h) (hB h hh') (hR h hh') h t (hh h hh') (ht h hh') N
        (le_trans (htle h hh') hN)
      simp only [hY]
      linarith
    calc |∑ h ∈ H, Y h| ≤ ∑ h ∈ H, |Y h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ H, (((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h / ((N : ℝ) + 1) + R h / (((N : ℝ) + 1) * ((N : ℝ) + 2)))) := Finset.sum_le_sum hbd
      _ ≤ ∑ h ∈ H, (((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h + R h) / ((N : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro h hh'
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have h2 : R h / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ R h / ((N : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left (hR0 h hh') hN1
            nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
          rw [add_div]
          linarith
      _ = _ := by
          have e1 : ∑ h ∈ H, ((h : ℝ) / t) * (|c h| / 2 + B h) =
              (∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro h _; ring
          have e2 : ∑ h ∈ H, ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h) =
              (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2 := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro h _; ring
          have e3 : ∑ h ∈ H, (B h + R h) / ((N : ℝ) + 1) =
              ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / ((N : ℝ) + 1) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((((∑ h ∈ H, B h) + ∑ h ∈ H, R h)) / ε)
  have hk := key (max N0 t) (le_max_right _ _)
  have hS : 0 ≤ (∑ h ∈ H, B h) + ∑ h ∈ H, R h :=
    add_nonneg (Finset.sum_nonneg hB0) (Finset.sum_nonneg hR0)
  have hsm : ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / (((max N0 t : ℕ) : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (N0 : ℝ) ≤ ((max N0 t : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    rw [div_le_iff₀ hε] at hN0
    nlinarith
  linarith

/-! ### the coverage function `coverSum` (root, from WeightedSum) -/

/-- the step weights of the table: `Dstep q P W d h k = W g h - W g (h-1)` (`W g (q-1)` read as `0`),
`g = gcd (d k) P`. -/
noncomputable def Dstep (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) : ℝ :=
  ((W (Nat.gcd (d * k) P) h : ℚ) : ℝ) - (if q < h then ((W (Nat.gcd (d * k) P) (h - 1) : ℚ) : ℝ) else 0)

theorem Dstep_tele (q : ℕ) (f : ℕ → ℝ) (n : ℕ) (hn : q ≤ n) :
    ∑ h ∈ Finset.Icc q n, (f h - (if q < h then f (h - 1) else 0)) = f n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : q < n + 1 := by omega
    simp only [this, ite_true, Nat.add_sub_cancel]
    ring

/-- `W g s` as a sum of its steps, for `s ≥ q`, when `W g s = 0` for `s ≥ Hm`. -/
theorem W_steps (q Hm : ℕ) (f : ℕ → ℝ) (hz : ∀ s, Hm ≤ s → f s = 0) (s : ℕ) (hs : q ≤ s) :
    ∑ h ∈ Finset.Icc q Hm, (if h ≤ s then (f h - (if q < h then f (h - 1) else 0)) else 0) = f s := by
  rw [← Finset.sum_filter]
  by_cases hH : Hm < q
  · have : Finset.Icc q Hm = ∅ := by simp; omega
    rw [this]; simp
    exact (hz s (by omega)).symm
  · have hqH : q ≤ Hm := by omega
    have e : (Finset.Icc q Hm).filter (fun h => h ≤ s) = Finset.Icc q (min s Hm) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [e, Dstep_tele q f _ (le_min hs hqH)]
    rcases le_total s Hm with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, hz Hm le_rfl, hz s h1]

theorem Dstep_sum_zero (q P Hm : ℕ) (W : ℕ → ℕ → ℚ) (d : ℕ)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) (k : ℕ) :
    ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k = 0 := by
  by_cases hH : Hm < q
  · have : Finset.Icc q Hm = ∅ := by simp; omega
    rw [this]; simp
  · unfold Dstep
    rw [Dstep_tele q (fun h => ((W (Nat.gcd (d * k) P) h : ℚ) : ℝ)) Hm (by omega)]
    simp [hz k Hm le_rfl]

theorem rcF_steps (q P Hm d t : ℕ) (W : ℕ → ℕ → ℚ) (hq : 1 ≤ q)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) :
    ((coverSum q P W d t : ℚ) : ℝ) =
      ∑ h ∈ Finset.Icc q Hm, ∑ k ∈ Finset.Icc 1 (t / h), Dstep q P W d h k / k := by
  unfold coverSum
  push_cast
  have h1 : ∀ j ∈ Finset.Icc 1 (t / q),
      ((W (Nat.gcd (d * j) P) (t / j) : ℚ) : ℝ) / j =
      ∑ h ∈ Finset.Icc q Hm, (if h ≤ t / j then Dstep q P W d h j / j else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjq : q ≤ t / j := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).1 hj.2
      nlinarith
    have := W_steps q Hm (fun s => ((W (Nat.gcd (d * j) P) s : ℚ) : ℝ))
      (fun s hs => by simp [hz j s hs]) (t / j) hjq
    rw [← this, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    unfold Dstep
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.mem_Icc] at hh
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hj3⟩
    refine ⟨hj1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at hj3 ⊢
    nlinarith
  · rintro ⟨hj1, hj2⟩
    have h2 : j * h ≤ t := (Nat.le_div_iff_mul_le (by omega)).1 hj2
    refine ⟨⟨hj1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    · rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith

theorem per_mod (g : ℕ → ℝ) (P : ℕ) (hg : ∀ x, g (x + P) = g x) : ∀ n x, g (x + n * P) = g x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [Nat.succ_mul, ← add_assoc, hg, ih]

-- Bounds for running sums over one period hold for all lengths.
theorem period_reduce (D : ℕ → ℝ) (c m B R : ℝ) (P : ℕ) (hP : 0 < P)
    (hper : ∀ k, D (k + P) = D k)
    (hc : c * P = ∑ k ∈ Finset.Icc 1 P, D k)
    (hm : m * P = ∑ x ∈ range P, ∑ j ∈ range x, (D (j + 1) - c))
    (hB : ∀ x < P, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x < P, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R) :
    (∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B) ∧
    (∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R) := by
  set S : ℕ → ℝ := fun x => ∑ j ∈ range x, (D (j + 1) - c) with hS
  set Rr : ℕ → ℝ := fun x => ∑ j ∈ range x, (S (j + 1) - m) with hRr
  have hSP : S P = 0 := by
    simp only [hS]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have : ∑ j ∈ range P, D (j + 1) = ∑ k ∈ Finset.Icc 1 P, D k := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => D k) 0 P 1]
      congr 1
    rw [this, ← hc]; ring
  have hSper : ∀ x, S (x + P) = S x := by
    intro x
    simp only [hS]
    rw [add_comm x P, Finset.sum_range_add]
    have h1 : ∑ j ∈ range P, (D (j + 1) - c) = 0 := hSP
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [show P + j + 1 = j + 1 + P by ring, hper]
  have hRP : Rr P = 0 := by
    simp only [hRr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have h1 : ∑ j ∈ range P, S (j + 1) = ∑ x ∈ range P, S x := by
      have a1 := Finset.sum_range_succ' S P
      have a2 := Finset.sum_range_succ S P
      have a3 : S 0 = 0 := by simp [hS]
      rw [a3] at a1
      linarith
    rw [h1, ← hm]; ring
  have hRper : ∀ x, Rr (x + P) = Rr x := by
    intro x
    simp only [hRr]
    rw [add_comm x P, Finset.sum_range_add]
    have h1 : ∑ j ∈ range P, (S (j + 1) - m) = 0 := hRP
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [show P + j + 1 = j + 1 + P by ring, hSper]
  have hSm := per_mod S P hSper
  have hRm := per_mod Rr P hRper
  constructor
  · intro x
    have e : S x = S (x % P) := by
      have := hSm (x / P) (x % P)
      rw [Nat.mod_add_div'] at this
      exact this
    have h2 := hB (x % P) (Nat.mod_lt _ hP)
    show |S x - m| ≤ B
    rw [e]
    exact h2
  · intro x
    have e : Rr x = Rr (x % P) := by
      have := hRm (x / P) (x % P)
      rw [Nat.mod_add_div'] at this
      exact this
    have h2 := hR (x % P) (Nat.mod_lt _ hP)
    show |Rr x| ≤ R
    rw [e]
    exact h2

-- The change of the weight at the step h, as a rational number.
/-- the same step weights as a rational. -/
def weightStep (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) : ℚ :=
  W (Nat.gcd (d * k) P) h - (if q < h then W (Nat.gcd (d * k) P) (h - 1) else 0)

theorem Dstep_eq (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) :
    Dstep q P W d h k = ((weightStep q P W d h k : ℚ) : ℝ) := by
  unfold Dstep weightStep
  split_ifs <;> push_cast <;> ring

theorem Dstep_per (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) :
    Dstep q P W d h (k + P) = Dstep q P W d h k := by
  unfold Dstep
  rw [mul_add, mul_comm d P]
  rw [Nat.gcd_add_mul_left_left]

-- The lemma that gives the sharp tail of a weighted sum from bounds on one period.
/-- THE LEMMA FOR A WEIGHT TABLE.  Table `W` (rational, only `W g s` with `s ≥ q` matters) with `W (gcd (d k) P) s = 0`
for `s ≥ Hm`.  For each step `h ∈ [q, Hm]` let `D h k = weightStep q P W d h k` (the step of `W` at `h`; period `P` in `k`),
`c h` its mean over a period, `S_h x = ∑_{j<x} (D h (j+1) - c h)`, `m h` the mean of `S_h` over `x < P`,
`B h ≥ max_{x<P} |S_h x - m h|`, `R h ≥ max_{x<P} |∑_{j<x} (S_h (j+1) - m h)|`.  Then for every `t ≥ 4 Hm`,
`|F(t) + ∑_h c_h log h| ≤ E1/t + E2/t²` with `F = coverSum q P W d` and
`E1 = ∑_h h (B_h + |c_h|/2)`, `E2 = ∑_h h² (3|c_h|/8 + 2 R_h)`.  (So `L = -∑ c_h log h`.) -/
theorem sharp_tail_bound (q P Hm d : ℕ) (W : ℕ → ℕ → ℚ) (hq : 1 ≤ q) (hP : 0 < P)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) (c m B R : ℕ → ℚ)
    (hc : ∀ h ∈ Finset.Icc q Hm, c h * P = ∑ k ∈ Finset.Icc 1 P, weightStep q P W d h k)
    (hm : ∀ h ∈ Finset.Icc q Hm, m h * P =
      ∑ x ∈ range P, ∑ j ∈ range x, (weightStep q P W d h (j + 1) - c h))
    (hB : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |(∑ j ∈ range x, (weightStep q P W d h (j + 1) - c h)) - m h| ≤ B h)
    (hR : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (weightStep q P W d h (i + 1) - c h)) - m h)| ≤ R h)
    (t : ℕ) (ht0 : 0 < t) (ht : 4 * Hm ≤ t) :
    |((coverSum q P W d t : ℚ) : ℝ) + ∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ) * Real.log h| ≤
      ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) * (B h + |c h| / 2) : ℚ) : ℝ) / t +
        ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) ^ 2 * (3 * |c h| / 8 + 2 * R h) : ℚ) : ℝ) / (t : ℝ) ^ 2 := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have red : ∀ h ∈ Finset.Icc q Hm,
      (∀ x, |(∑ j ∈ range x, (Dstep q P W d h (j + 1) - ((c h : ℚ) : ℝ))) - ((m h : ℚ) : ℝ)| ≤ ((B h : ℚ) : ℝ)) ∧
      (∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dstep q P W d h (i + 1) - ((c h : ℚ) : ℝ))) -
        ((m h : ℚ) : ℝ))| ≤ ((R h : ℚ) : ℝ)) := by
    intro h hh
    apply period_reduce (Dstep q P W d h) _ _ _ _ P hP (fun k => Dstep_per q P W d h k)
    · have := congrArg (fun r : ℚ => (r : ℝ)) (hc h hh)
      simp only [Dstep_eq]
      push_cast at this
      exact this
    · have := congrArg (fun r : ℚ => (r : ℝ)) (hm h hh)
      simp only [Dstep_eq]
      push_cast at this
      exact this
    · intro x hx
      have := hB h hh x hx
      have h2 : (((|(∑ j ∈ range x, (weightStep q P W d h (j + 1) - c h)) - m h| : ℚ)) : ℝ) ≤ ((B h : ℚ) : ℝ) := by
        exact_mod_cast this
      simp only [Dstep_eq]
      push_cast at h2
      exact h2
    · intro x hx
      have := hR h hh x hx
      have h2 : ((|∑ j ∈ range x, ((∑ i ∈ range (j + 1), (weightStep q P W d h (i + 1) - c h)) - m h)| : ℚ) : ℝ) ≤
          ((R h : ℚ) : ℝ) := by exact_mod_cast this
      simp only [Dstep_eq]
      push_cast at h2
      exact h2
  have hD : ∀ k, ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k = 0 := fun k => Dstep_sum_zero q P Hm W d hz k
  have hcs : ∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ) = 0 := by
    have h1 : (∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ)) * P =
        ∑ k ∈ Finset.Icc 1 P, ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k := by
      rw [Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      have := congrArg (fun r : ℚ => (r : ℝ)) (hc h hh)
      push_cast at this
      simp only [Dstep_eq]
      exact this
    rw [Finset.sum_congr rfl (fun k _ => hD k)] at h1
    simp only [Finset.sum_const_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 hPr.ne'
  have := sharp_sum (Finset.Icc q Hm) (Dstep q P W d) (fun h => ((c h : ℚ) : ℝ)) (fun h => ((m h : ℚ) : ℝ))
    (fun h => ((B h : ℚ) : ℝ)) (fun h => ((R h : ℚ) : ℝ))
    (fun h hh => by rw [Finset.mem_Icc] at hh; omega)
    (fun h hh => (red h hh).1) (fun h hh => (red h hh).2) hD hcs t ht0
    (fun h hh => by rw [Finset.mem_Icc] at hh; omega)
  rw [← rcF_steps q P Hm d t W hq hz] at this
  push_cast
  convert this using 3

def Sn (a : ℕ → ℤ) (P Cn : ℤ) (x : ℕ) : ℤ := ∑ j ∈ range x, (P * a (j + 1) - Cn)
-- The sum of the running sums, centred by their mean.
def secondSum (a : ℕ → ℤ) (P Cn Mn : ℤ) (x : ℕ) : ℤ := ∑ j ∈ range x, (P * Sn a P Cn (j + 1) - Mn)

/-! ### logs, rational approximation `lgQ` with error `≤ 1/10^7` -/

def Lk (k : ℕ) : ℚ := 2 * ∑ i ∈ range 8, (1 / (2 * (k : ℚ) - 1)) ^ (2 * i + 1) / (2 * i + 1)
def lgQ (n : ℕ) : ℚ := ∑ k ∈ Icc 2 n, Lk k

/-! ### the final numeric check -/

def cq (DEN : ℚ) (Cl : List ℤ) (h : ℕ) : ℚ := (Cl.getD (h - 6) 0 : ℚ) / (DEN * 420)
def Bq (DEN : ℚ) (Bl : List ℤ) (h : ℕ) : ℚ := (Bl.getD (h - 6) 0 : ℚ) / (DEN * 420 ^ 2)
def Rq (DEN : ℚ) (Rl : List ℤ) (h : ℕ) : ℚ := (Rl.getD (h - 6) 0 : ℚ) / (DEN * 420 ^ 2)

def E1q (DEN : ℚ) (Cl Bl : List ℤ) : ℚ := ∑ h ∈ Finset.Icc (6:ℕ) 60, (h : ℚ) * (Bq DEN Bl h + |cq DEN Cl h| / 2)
def E2q (DEN : ℚ) (Cl Rl : List ℤ) : ℚ := ∑ h ∈ Finset.Icc (6:ℕ) 60, (h : ℚ) ^ 2 * (3 * |cq DEN Cl h| / 8 + 2 * Rq DEN Rl h)

def numOK (DEN : ℚ) (Cl Bl Rl : List ℤ) (N : ℕ) : Prop :=
  1 ≤ -(∑ h ∈ Finset.Icc 6 60, cq DEN Cl h * lgQ h) - (1 / 10 ^ 7) * (∑ h ∈ Finset.Icc 6 60, |cq DEN Cl h|)
    - E1q DEN Cl Bl / N - E2q DEN Cl Rl / (N : ℚ) ^ 2

instance (DEN : ℚ) (Cl Bl Rl : List ℤ) (N : ℕ) : Decidable (numOK DEN Cl Bl Rl N) := by unfold numOK; infer_instance

end SharpTail
end

section -- RowsTailBound
-- The sharp tail bound of the rows part of table 4b.


/-!
# RowsTailBound
-/
open Finset
open SharpTail (odd_series log_ratio_bound weightStep sharp_tail_bound)

-- The part of a weight table that consists of its rows below 60.
/-- the rows (`s < 60`) of a weight table -/
def rowsOnly (W : ℕ → ℕ → ℚ) (g s : ℕ) : ℚ := if s < 60 then W g s else 0

namespace RowsTail

/-! ### integer passes (the logs, Abel summation, blocks and `sharp_tail_bound` are now `SharpTail.*`) -/

-- One pass over a period that collects the sums and the extreme running sums.
def periodPass (D : ℕ → ℤ) (C T : ℤ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (List.range n).foldl (fun st j =>
    (st.1 + (420 * D (j + 1) - C),
     st.2.1 + (420 * (st.1 + (420 * D (j + 1) - C)) - T),
     max st.2.2.1 |420 * st.1 - T|, max st.2.2.2 |st.2.1|)) (0, 0, 0, 0)

-- The values of the full pass are the intended sums over the period.
theorem periodPass_eq (D : ℕ → ℤ) (C T : ℤ) (n : ℕ) :
    (periodPass D C T n).1 = ∑ j ∈ range n, (420 * D (j + 1) - C) ∧
    (periodPass D C T n).2.1 = ∑ j ∈ range n, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T) ∧
    (∀ x < n, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ (periodPass D C T n).2.2.1) ∧
    (∀ x < n, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ (periodPass D C T n).2.2.2) := by
  induction n with
  | zero => simp [periodPass]
  | succ n ih =>
    unfold periodPass at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, Finset.sum_range_succ]
    · rw [h1, h2, Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
      · exact le_trans (h3 x hx) (le_max_left _ _)
      · subst hx; rw [h1]; exact le_max_right _ _
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
      · exact le_trans (h4 x hx) (le_max_left _ _)
      · subst hx; rw [h2]; exact le_max_right _ _

-- The first two values of a pass over a period.
def periodPassShort (D : ℕ → ℤ) (C : ℤ) (n : ℕ) : ℤ × ℤ :=
  ((periodPass D C 0 n).1, (periodPass D C 0 n).2.1 / 420 - (periodPass D C 0 n).1)

-- The short pass gives the intended sums over the period.
theorem periodPassShort_eq (D : ℕ → ℤ) (C : ℤ) (n : ℕ) :
    (periodPassShort D C n).1 = ∑ j ∈ range n, (420 * D (j + 1) - C) ∧
    (periodPassShort D C n).2 = ∑ x ∈ range n, ∑ j ∈ range x, (420 * D (j + 1) - C) := by
  obtain ⟨h1, h2, -⟩ := periodPass_eq D C 0 n
  refine ⟨h1, ?_⟩
  have e := Finset.sum_range_succ' (fun x => ∑ j ∈ range x, (420 * D (j + 1) - C)) n
  rw [Finset.sum_range_succ, Finset.sum_range_zero, add_zero] at e
  unfold periodPassShort
  simp only [h1, h2, sub_zero, ← Finset.mul_sum, ← e, Int.mul_ediv_cancel_left _ (by norm_num : (420 : ℤ) ≠ 0),
    add_sub_cancel_right]

-- Turns the whole numbers of a pass into the rational bounds that the tail lemma needs.
theorem periodPass_bridge (D : ℕ → ℤ) (d : ℕ → ℚ) (hd : ∀ k, d k = (D k : ℚ) / 1000000) (C T mB mR : ℤ)
    (hC : C = ∑ j ∈ range 420, D (j + 1))
    (hT : T = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D (j + 1) - C))
    (hB : ∀ x < 420, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ mB)
    (hR : ∀ x < 420, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ mR) :
    ((C : ℚ) / 420000000) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, d k ∧
    ((T : ℚ) / (420 * 420000000)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000) ∧
    (∀ x < 420, |(∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000)) - (T : ℚ) / (420 * 420000000)| ≤
      (mB : ℚ) / (420 * 420000000)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 420000000)) -
      (T : ℚ) / (420 * 420000000))| ≤ (mR : ℚ) / (420 * 420000000)) := by
  have es : ∀ x, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000) =
      ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 420000000 := by
    intro x
    rw [Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hd]; push_cast; ring
  have em : ∀ y : ℤ, (y : ℚ) / 420000000 - (T : ℚ) / (420 * 420000000) = ((420 * y - T : ℤ) : ℚ) / (420 * 420000000) :=
    fun y => by push_cast; ring
  have ab : ∀ y m : ℤ, |y| ≤ m → |(y : ℚ) / (420 * 420000000)| ≤ (m : ℚ) / (420 * 420000000) := fun y m h => by
    rw [abs_div, abs_of_pos (a := (420 * 420000000 : ℚ)) (by norm_num)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [show Icc 1 420 = Ico (0 + 1) (420 + 1) from rfl, ← Finset.sum_Ico_add' d, ← Finset.range_eq_Ico]
    simp only [hd, hC, ← Finset.sum_div]
    push_cast; ring
  · rw [Finset.sum_congr rfl (fun x _ => es x), ← Finset.sum_div, hT]
    push_cast; ring
  · rw [es, em]
    exact ab _ _ (hB x hx)
  · rw [Finset.sum_congr rfl (fun j _ => by rw [es, em]), ← Finset.sum_div, ← Int.cast_sum]
    exact ab _ _ (hR x hx)

theorem wRow_W4b (g s : ℕ) (hs : s ≤ 60) : rowsOnly tableWeight g s = tableWeight g s := by
  unfold rowsOnly
  split_ifs with h
  · rfl
  · have : s = 60 := by omega
    subst this
    unfold tableWeight weightMillionths
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem wRow_zero (g s : ℕ) (hs : 60 ≤ s) : rowsOnly tableWeight g s = 0 := by
  unfold rowsOnly; rw [if_neg (by omega)]

/-! ## Part B: the two passes over one period, with forced natural numbers only, for the kernel

A signed value is a pair of natural numbers and stands for their difference. -/

open ExactScan (packRow weightAt mem_divs weight_below_six)
open GreedyCover (force force_eq)

/-- the weights of the row of `g` as one number -/
def row_number (g : ℕ) : ℕ := packRow (expandRuns (rowRuns g)) 6

/-- the rows that the divisor `d` meets at the 420 places of one period -/
def period_rows (d : ℕ) : List ℕ := (List.range 420).map fun j => row_number (Nat.gcd (d * (j + 1)) 420)

/-- the step of the weights at `h` for the gcd of `d * k` with 420, in millionths -/
def Dn (d h k : ℕ) : ℤ :=
  (weightAt (row_number (Nat.gcd (d * k) 420)) h : ℤ) - weightAt (row_number (Nat.gcd (d * k) 420)) (h - 1)

def row_check : (tableDivisors.all fun g => (List.range 56).all fun i =>
    Nat.beq (weightAt (row_number g) (i + 5)) (weightMillionths g (i + 5))) = true := by decide +kernel

theorem Dq_eq (d h k : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) :
    weightStep 6 420 (rowsOnly tableWeight) d h k = (Dn d h k : ℚ) / 1000000 := by
  have hg : Nat.gcd (d * k) 420 ∣ 420 := Nat.gcd_dvd_right _ _
  have w : ∀ j, 5 ≤ j → j ≤ 60 → weightAt (row_number (Nat.gcd (d * k) 420)) j = weightMillionths (Nat.gcd (d * k) 420) j := by
    intro j h5 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 5 := ⟨j - 5, by omega⟩
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 row_check _ (mem_divs _ hg)) i
      (List.mem_range.2 (by omega)))
  unfold weightStep Dn
  rw [w h (by omega) h60, w (h - 1) (by omega) (by omega), wRow_W4b _ _ h60]
  split_ifs with h7
  · rw [wRow_W4b _ _ (by omega)]
    unfold tableWeight
    push_cast; ring
  · rw [show h - 1 = 5 by omega, weight_below_six _ 5 (by omega)]
    unfold tableWeight
    push_cast; ring

def force_list {α : Type} : List ℕ → (List ℕ → α) → α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    fun a _ ih k => force a fun a => ih fun l => k (a :: l)

theorem force_list_eq {α : Type} (L : List ℕ) (k : List ℕ → α) : force_list L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons a L ih =>
    change force a (fun a => force_list L fun l => k (a :: l)) = _
    rw [force_eq, ih]

/-- Computing a number first does not change the result. The loops below do it with the bare recursor, not with `force`,
so that no definition is unfolded there: con-ron limits how many one check may unfold. -/
theorem strict_eq {α : Type} (n : ℕ) (k : ℕ → α) :
    Nat.rec (motive := fun _ => (ℕ → α) → α) (fun g => g 0) (fun m _ g => g (Nat.succ m)) n k = k n := by cases n <;> rfl

/-- the next round of a loop: the one definition that each round unfolds, so that no kernel recurses through all rounds -/
def again {α : Type} (loop : α) : α := loop

/-- first pass: the sums of the weights at `h` and at `h - 1`, and the sums of their running sums -/
def first_pass {α : Type} (h : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → α) → α) (fun a b s t k => k a b s t)
    fun R _ ih a b s t k => Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
      (Nat.add a (weightAt R h)) fun a' => Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (Nat.add b (weightAt R (Nat.sub h 1))) fun b' =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (Nat.add s a) fun s' => Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
          (Nat.add t b) fun t' => again ih a' b' s' t' k

theorem first_pass_eq {α : Type} (h : ℕ) (R a b s t : ℕ → ℕ) (ha : ∀ i, a (i + 1) = a i + weightAt (R i) h)
    (hb : ∀ i, b (i + 1) = b i + weightAt (R i) (h - 1)) (hs : ∀ i, s (i + 1) = s i + a i) (ht : ∀ i, t (i + 1) = t i + b i)
    (k : ℕ → ℕ → ℕ → ℕ → α) (n i : ℕ) : first_pass h ((List.range' i n).map R) (a i) (b i) (s i) (t i) k =
      k (a (i + n)) (b (i + n)) (s (i + n)) (t (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, ← Nat.add_assoc i n 1, Nat.add_right_comm i n 1]
    refine (strict_eq _ _).trans ((strict_eq _ _).trans ((strict_eq _ _).trans ((strict_eq _ _).trans ?_)))
    simp only [Nat.add_eq, Nat.sub_eq, ← ha, ← hb, ← hs, ← ht]
    exact ih (i + 1)

def gap (x y : ℕ) : ℕ := Nat.add (Nat.sub x y) (Nat.sub y x)

def larger (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

theorem gap_eq (x y : ℕ) : gap x y = ((x : ℤ) - y).natAbs := by
  change x - y + (y - x) = _
  omega

theorem larger_eq (x y : ℕ) : larger x y = max x y := by
  simp only [larger, Bool.cond_eq_ite, Nat.ble_eq, max_def]

/-- second pass: the largest distances of the two running sums from their means -/
def second_pass {α : Type} (h A B P Q : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → α) → α) (fun _ _ _ _ m r k => k m r)
    fun R _ ih p q u v m r k =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (Nat.add p (Nat.add (Nat.mul 420 (weightAt R h)) B)) fun p' =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (Nat.add q (Nat.add (Nat.mul 420 (weightAt R (Nat.sub h 1))) A)) fun q' =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (Nat.add u (Nat.add (Nat.mul 420 p') Q)) fun u' => Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
          (Nat.add v (Nat.add (Nat.mul 420 q') P)) fun v' =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (larger m (gap (Nat.add (Nat.mul 420 p) Q) (Nat.add (Nat.mul 420 q) P))) fun m' =>
      Nat.rec (motive := fun _ => (ℕ → _) → _) (fun g => g 0) (fun m _ g => g (Nat.succ m))
        (larger r (gap u v)) fun r' => again ih p' q' u' v' m' r' k

theorem second_pass_eq {α : Type} (h A B P Q : ℕ) (R p q u v m r : ℕ → ℕ)
    (hp : ∀ i, p (i + 1) = p i + (420 * weightAt (R i) h + B)) (hq : ∀ i, q (i + 1) = q i + (420 * weightAt (R i) (h - 1) + A))
    (hu : ∀ i, u (i + 1) = u i + (420 * p (i + 1) + Q)) (hv : ∀ i, v (i + 1) = v i + (420 * q (i + 1) + P))
    (hm : ∀ i, m (i + 1) = larger (m i) (gap (420 * p i + Q) (420 * q i + P)))
    (hr : ∀ i, r (i + 1) = larger (r i) (gap (u i) (v i))) (k : ℕ → ℕ → α) (n i : ℕ) :
    second_pass h A B P Q ((List.range' i n).map R) (p i) (q i) (u i) (v i) (m i) (r i) k = k (m (i + n)) (r (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, ← Nat.add_assoc i n 1, Nat.add_right_comm i n 1]
    refine (strict_eq _ _).trans ((strict_eq _ _).trans ((strict_eq _ _).trans ((strict_eq _ _).trans
      ((strict_eq _ _).trans ((strict_eq _ _).trans ?_)))))
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, ← hp, ← hq, ← hu, ← hv, ← hm, ← hr]
    exact ih (i + 1)

/-- both passes of the step `h`: hands `A B P Q m r` to `k`; the mean of the steps is `A - B` (in 420ths), the mean of
their running sums `P - Q`, and `m`, `r` bound the distances of the running sums and of their sums from these means -/
def step_numbers {α : Type} (h : ℕ) (L : List ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) : α :=
  first_pass h L 0 0 0 0 fun A B s t =>
    force (Nat.add (Nat.mul 420 s) (Nat.mul 87990 B)) fun P => force (Nat.add (Nat.mul 420 t) (Nat.mul 87990 A)) fun Q =>
    second_pass h A B P Q L 0 0 0 0 0 0 fun m r => k A B P Q m r

def Cn (d h : ℕ) : ℤ := step_numbers h (period_rows d) fun A B _ _ _ _ => (A : ℤ) - B
def secondSum (d h : ℕ) : ℤ := step_numbers h (period_rows d) fun _ _ P Q _ _ => (P : ℤ) - Q
def Bn (d h : ℕ) : ℕ := step_numbers h (period_rows d) fun _ _ _ _ m _ => m
def Rn (d h : ℕ) : ℕ := step_numbers h (period_rows d) fun _ _ _ _ _ r => r

theorem sup_step (f : ℕ → ℕ) (n : ℕ) : (range (n + 1)).sup f = larger ((range n).sup f) (f n) := by
  rw [larger_eq, Finset.range_add_one, Finset.sup_insert, max_comm]

/-- what the two passes hand on, and that it is the sums and bounds that `periodPass_bridge` needs -/
def step_sums (d h : ℕ) : ∃ A B P Q m r : ℕ,
    (∀ {α : Type} (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α), step_numbers h (period_rows d) k = k A B P Q m r) ∧
    (A : ℤ) - B = ∑ j ∈ range 420, Dn d h (j + 1) ∧
    (P : ℤ) - Q = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn d h (j + 1) - ((A : ℤ) - B)) ∧
    (∀ x < 420, |420 * (∑ j ∈ range x, (420 * Dn d h (j + 1) - ((A : ℤ) - B))) - ((P : ℤ) - Q)| ≤ (m : ℤ)) ∧
    (∀ x < 420, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * Dn d h (i + 1) - ((A : ℤ) - B))) -
      ((P : ℤ) - Q))| ≤ (r : ℤ)) := by
  set R : ℕ → ℕ := fun j => row_number (Nat.gcd (d * (j + 1)) 420)
  set a : ℕ → ℕ := fun n => ∑ j ∈ range n, weightAt (R j) h with ha
  set b : ℕ → ℕ := fun n => ∑ j ∈ range n, weightAt (R j) (h - 1) with hb
  set s : ℕ → ℕ := fun n => ∑ j ∈ range n, a j with hs
  set t : ℕ → ℕ := fun n => ∑ j ∈ range n, b j with ht
  set P := 420 * s 420 + 87990 * b 420 with hP
  set Q := 420 * t 420 + 87990 * a 420 with hQ
  set p : ℕ → ℕ := fun n => ∑ j ∈ range n, (420 * weightAt (R j) h + b 420) with hp
  set q : ℕ → ℕ := fun n => ∑ j ∈ range n, (420 * weightAt (R j) (h - 1) + a 420) with hq
  set u : ℕ → ℕ := fun n => ∑ j ∈ range n, (420 * p (j + 1) + Q) with hu
  set v : ℕ → ℕ := fun n => ∑ j ∈ range n, (420 * q (j + 1) + P) with hv
  set m : ℕ → ℕ := fun n => (range n).sup fun x => gap (420 * p x + Q) (420 * q x + P) with hm
  set r : ℕ → ℕ := fun n => (range n).sup fun x => gap (u x) (v x) with hr
  have hC : ∀ x, ∑ j ∈ range x, (420 * Dn d h (j + 1) - ((a 420 : ℤ) - b 420)) = (p x : ℤ) - q x := by
    intro x
    simp only [hp, hq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change 420 * ((weightAt (R j) h : ℤ) - weightAt (R j) (h - 1)) - _ = _
    push_cast; ring
  have hT : (P : ℤ) - Q = ∑ x ∈ range 420, ((p x : ℤ) - q x) := by
    have e : ∀ x, (p x : ℤ) - q x = 420 * ((a x : ℤ) - b x) - x * ((a 420 : ℤ) - b 420) := by
      intro x
      simp only [hp, hq, ha, hb, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      push_cast; ring
    have n : ∑ x ∈ range 420, (x : ℤ) = 87990 := by decide +kernel
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_sub_distrib, n, hP, hQ, hs, ht]
    push_cast; ring
  have hU : ∀ x, ∑ j ∈ range x, (420 * ((p (j + 1) : ℤ) - q (j + 1)) - ((P : ℤ) - Q)) = (u x : ℤ) - v x := by
    intro x
    simp only [hu, hv, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have le_sup : ∀ (f g : ℕ → ℕ) (x : ℕ), x < 420 →
      |(f x : ℤ) - g x| ≤ (((range 420).sup fun y => gap (f y) (g y) : ℕ) : ℤ) := by
    intro f g x hx
    rw [Int.abs_eq_natAbs, ← gap_eq]
    exact_mod_cast Finset.le_sup (f := fun y => gap (f y) (g y)) (mem_range.2 hx)
  refine ⟨a 420, b 420, P, Q, m 420, r 420, fun k => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold step_numbers period_rows
    rw [List.range_eq_range']
    refine (first_pass_eq h R a b s t (fun i => Finset.sum_range_succ _ _) (fun i => Finset.sum_range_succ _ _)
      (fun i => Finset.sum_range_succ _ _) (fun i => Finset.sum_range_succ _ _) _ 420 0).trans ?_
    simp only [Nat.zero_add, force_eq, Nat.add_eq, Nat.mul_eq, ← hP, ← hQ]
    exact (second_pass_eq h (a 420) (b 420) P Q R p q u v m r (fun i => Finset.sum_range_succ _ _)
      (fun i => Finset.sum_range_succ _ _) (fun i => Finset.sum_range_succ _ _) (fun i => Finset.sum_range_succ _ _)
      (fun i => sup_step _ i) (fun i => sup_step _ i) _ 420 0).trans (by rw [Nat.zero_add])
  · change _ = ∑ j ∈ range 420, ((weightAt (R j) h : ℤ) - weightAt (R j) (h - 1))
    rw [Finset.sum_sub_distrib, ha, hb]
    push_cast; rfl
  · rw [hT]
    exact Finset.sum_congr rfl fun x _ => (hC x).symm
  · rw [hC, show 420 * ((p x : ℤ) - q x) - ((P : ℤ) - Q) = ((420 * p x + Q : ℕ) : ℤ) - (420 * q x + P : ℕ) by push_cast; ring]
    exact le_sup (fun x => 420 * p x + Q) (fun x => 420 * q x + P) x hx
  · simp only [hC, hU]
    exact le_sup u v x hx

/-! ## Part C: the error sums, summed over the steps `6 ≤ h ≤ 60` -/

def e1t (d h : ℕ) : ℕ := h * (Bn d h + 210 * (Cn d h).natAbs)
def e2t (d h : ℕ) : ℕ := h ^ 2 * (315 * (Cn d h).natAbs + 4 * Rn d h)

-- The numerator of the first error term of the divisor d.
/-- the two error numerators of the divisor `d` -/
def errorNumerator1 (d : ℕ) : ℕ := ∑ h ∈ Icc 6 60, e1t d h
-- The numerator of the second error term of the divisor d.
def errorNumerator2 (d : ℕ) : ℕ := ∑ h ∈ Icc 6 60, e2t d h

/-- add the two error terms of each step in `hs` to `E` and `F` -/
def error_loop {α : Type} (L hs : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → α) → α) (fun E F k => k E F)
    (fun h _ ih E F k => step_numbers h L fun A B _ _ m r => force (gap A B) fun c =>
      force (Nat.add E (Nat.mul h (Nat.add m (Nat.mul 210 c)))) fun E =>
      force (Nat.add F (Nat.mul (Nat.mul h h) (Nat.add (Nat.mul 315 c) (Nat.mul 4 r)))) fun F => again ih E F k) hs

theorem error_loop_eq {α : Type} (d : ℕ) (hs : List ℕ) (E F : ℕ) (k : ℕ → ℕ → α) :
    error_loop (period_rows d) hs E F k = k (E + (hs.map (e1t d)).sum) (F + (hs.map (e2t d)).sum) := by
  induction hs generalizing E F with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨A, B, P, Q, m, r, e, -⟩ := step_sums d h
    change step_numbers h (period_rows d) (fun A B _ _ m r => force (gap A B) fun c =>
      force (Nat.add E (Nat.mul h (Nat.add m (Nat.mul 210 c)))) fun E =>
      force (Nat.add F (Nat.mul (Nat.mul h h) (Nat.add (Nat.mul 315 c) (Nat.mul 4 r)))) fun F =>
        error_loop (period_rows d) hs E F k) = _
    simp only [List.map_cons, List.sum_cons, e1t, e2t, Cn, Bn, Rn, e, force_eq, gap_eq, ih, sq, ← Nat.add_assoc]
    rfl

-- Computes both error numerators of the divisor d in one pass and hands them on.
/-- hands `errorNumerator1 d` and `errorNumerator2 d` to `k` -/
def error_sums {α : Type} (d : ℕ) (k : ℕ → ℕ → α) : α :=
  force_list (period_rows d) fun L => error_loop L (List.range' 6 55) 0 0 k

-- The one pass gives the two error numerators.
theorem error_sums_eq {α : Type} (d : ℕ) (k : ℕ → ℕ → α) : error_sums d k = k (errorNumerator1 d) (errorNumerator2 d) := by
  unfold error_sums
  rw [force_list_eq, error_loop_eq, Nat.zero_add, Nat.zero_add]
  rfl

-- The sum of f over the numbers below n.
def rangeSum (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range n, f k

-- This sum is the usual sum over a range.
theorem rangeSum_eq (f : ℕ → ℤ) (n : ℕ) : rangeSum f n = ∑ k ∈ range n, f k := rfl

/-! ### the quantities of the general lemma -/

-- The coefficient of log h in the limit of the rows part for the divisor d.
def rowLogCoeff (d h : ℕ) : ℚ := (Cn d h : ℚ) / 420000000
def BB (d h : ℕ) : ℚ := (Bn d h : ℚ) / (420 * 420000000)
def RR (d h : ℕ) : ℚ := (Rn d h : ℚ) / (420 * 420000000)
def mm (d h : ℕ) : ℚ := (secondSum d h : ℚ) / (420 * 420000000)

theorem bridge_h (d h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) :
    rowLogCoeff d h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, weightStep 6 420 (rowsOnly tableWeight) d h k ∧
    mm d h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (weightStep 6 420 (rowsOnly tableWeight) d h (j + 1) - rowLogCoeff d h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (weightStep 6 420 (rowsOnly tableWeight) d h (j + 1) - rowLogCoeff d h)) - mm d h| ≤ BB d h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (weightStep 6 420 (rowsOnly tableWeight) d h (i + 1) - rowLogCoeff d h)) - mm d h)| ≤ RR d h) := by
  obtain ⟨A, B, P, Q, m, r, e, hC, hT, hB, hR⟩ := step_sums d h
  unfold rowLogCoeff mm BB RR Cn secondSum Bn Rn
  simp only [e]
  exact periodPass_bridge (Dn d h) (fun k => weightStep 6 420 (rowsOnly tableWeight) d h k) (fun k => Dq_eq d h k h6 h60) _ _ m r hC hT hB hR

-- The first error term of the sharp tail for the divisor d.
/-- the error terms of the sharp tail for the divisor `d` -/
def tailError1 (d : ℕ) : ℚ := (errorNumerator1 d : ℚ) / (420 * 420000000)
-- The second error term of the sharp tail for the divisor d.
def tailError2 (d : ℕ) : ℚ := (errorNumerator2 d : ℚ) / (840 * 420000000)

-- The sharp tail bound of the rows part of table 4b for every divisor of 420 from 240 on.
/-- the sharp tail of the rows part of table 4b for every divisor `d` of 420, every `t ≥ 240`. -/
theorem rows_sharp_tail (d t : ℕ) (ht : 240 ≤ t) :
    |((coverSum 6 420 (rowsOnly tableWeight) d t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 60, ((rowLogCoeff d h : ℚ) : ℝ) * Real.log h| ≤
      ((tailError1 d : ℚ) : ℝ) / t + ((tailError2 d : ℚ) : ℝ) / (t : ℝ) ^ 2 := by
  have b := fun h (hh : h ∈ Icc 6 60) => bridge_h d h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2
  have e1 : (∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) * (BB d h + |rowLogCoeff d h| / 2)) = tailError1 d := by
    rw [tailError1, errorNumerator1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold BB rowLogCoeff e1t
    rw [abs_div, Nat.abs_ofNat]
    push_cast [Nat.cast_natAbs]
    ring
  have e2 : (∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) ^ 2 * (3 * |rowLogCoeff d h| / 8 + 2 * RR d h)) = tailError2 d := by
    rw [tailError2, errorNumerator2, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold RR rowLogCoeff e2t
    rw [abs_div, Nat.abs_ofNat]
    push_cast [Nat.cast_natAbs]
    ring
  have H := sharp_tail_bound 6 420 60 d (rowsOnly tableWeight) (by norm_num) (by norm_num) (fun k s hs => wRow_zero _ _ hs)
    (rowLogCoeff d) (mm d) (BB d) (RR d) (fun h hh => (b h hh).1) (fun h hh => (b h hh).2.1) (fun h hh => (b h hh).2.2.1)
    (fun h hh => (b h hh).2.2.2) t (by omega) (by omega)
  rwa [e1, e2] at H

/-! ### rational bounds for `log h` (10 odd-series terms per step) -/

/-- `log ((k + 2) / (k + 1))` up to `incErr k` -/
def incLo (k : ℕ) : ℚ := (⌊2 * (∑ i ∈ range 10, (1 / (2 * (k : ℚ) + 3)) ^ (2 * i + 1) / (2 * i + 1)) * 10 ^ 15⌋ : ℚ) / 10 ^ 15
def incErr (k : ℕ) : ℚ := (⌈2 * (1 / (2 * (k : ℚ) + 3)) ^ 21 / (1 - 1 / (2 * (k : ℚ) + 3)) * 10 ^ 15⌉ + 1 : ℚ) / 10 ^ 15

theorem inc_bounds (k : ℕ) : |Real.log (((k : ℝ) + 2) / (k + 1)) - incLo k| ≤ incErr k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := log_ratio_bound (1 / (2 * (k : ℝ) + 3)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith) 10
  have e : (1 + 1 / (2 * (k : ℝ) + 3)) / (1 - 1 / (2 * (k : ℝ) + 3)) = ((k : ℝ) + 2) / (k + 1) := by
    have : (2 * (k : ℝ) + 3) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  set v : ℚ := 2 * ∑ i ∈ range 10, (1 / (2 * (k : ℚ) + 3)) ^ (2 * i + 1) / (2 * i + 1) with hv
  set w : ℚ := 2 * (1 / (2 * (k : ℚ) + 3)) ^ 21 / (1 - 1 / (2 * (k : ℚ) + 3)) with hw
  have q : |v - incLo k| + w ≤ incErr k := by
    have a : (⌊v * 10 ^ 15⌋ : ℚ) / 10 ^ 15 ≤ v := (div_le_iff₀ (by norm_num)).2 (Int.floor_le _)
    have b : v ≤ ((⌊v * 10 ^ 15⌋ : ℚ) + 1) / 10 ^ 15 := (le_div_iff₀ (by norm_num)).2 (Int.lt_floor_add_one _).le
    have c : w ≤ (⌈w * 10 ^ 15⌉ : ℚ) / 10 ^ 15 := (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)
    unfold incLo incErr
    rw [← hv, ← hw, abs_of_nonneg (sub_nonneg.2 a)]
    rw [add_div] at b ⊢
    linarith
  have h' : |Real.log (((k : ℝ) + 2) / (k + 1)) - v| ≤ w := by
    rw [hv, hw]; push_cast; exact h
  have q' : |(v : ℝ) - incLo k| + w ≤ incErr k := by exact_mod_cast q
  linarith [abs_sub_le (Real.log (((k : ℝ) + 2) / (k + 1))) v (incLo k)]

def LoQ (n : ℕ) : ℚ := ∑ k ∈ range n, incLo k
def ErrQ (n : ℕ) : ℚ := ∑ k ∈ range n, incErr k

theorem log_bounds (n : ℕ) : |Real.log ((n + 1 : ℕ) : ℝ) - LoQ n| ≤ ErrQ n := by
  have e : Real.log ((n + 1 : ℕ) : ℝ) = ∑ k ∈ range n, Real.log (((k : ℝ) + 2) / (k + 1)) := by
    have h := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) n
    rw [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
    rw [Nat.cast_add_one, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_div (by positivity) (by positivity), Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  rw [e, LoQ, ErrQ, Rat.cast_sum, Rat.cast_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => inc_bounds k)

/-- the kernel adds the two error sums of `d = 1` in one run -/
def one_check : error_sums 1 (fun e1 e2 => Nat.ble e1 (3194 * 17640000000) && Nat.ble e2 (600000 * 352800000000)) = true := by
  decide +kernel

def rows_num :
    -(9927319478 / 10 ^ 10 : ℚ) + ∑ h ∈ Icc 6 60, |rowLogCoeff 1 h| * ErrQ (h - 1) ≤ ∑ h ∈ Icc 6 60, rowLogCoeff 1 h * LoQ (h - 1) ∧
    ∑ h ∈ Icc 6 60, rowLogCoeff 1 h * LoQ (h - 1) + ∑ h ∈ Icc 6 60, |rowLogCoeff 1 h| * ErrQ (h - 1) ≤ -(9927319455 / 10 ^ 10) := by
  unfold rowLogCoeff LoQ ErrQ incLo incErr
  decide +kernel

-- Two-sided bounds for the logarithm sum of the rows part for divisor 1.
/-- the rows' log sum, both sides -/
theorem rows_log_bounds :
    -(9927319478 / 10 ^ 10 : ℝ) ≤ ∑ h ∈ Icc 6 60, (rowLogCoeff 1 h : ℝ) * Real.log h ∧
    ∑ h ∈ Icc 6 60, (rowLogCoeff 1 h : ℝ) * Real.log h ≤ -(9927319455 / 10 ^ 10 : ℝ) := by
  have H : |∑ h ∈ Icc 6 60, (rowLogCoeff 1 h : ℝ) * Real.log h - ((∑ h ∈ Icc 6 60, rowLogCoeff 1 h * LoQ (h - 1) : ℚ) : ℝ)| ≤
      ((∑ h ∈ Icc 6 60, |rowLogCoeff 1 h| * ErrQ (h - 1) : ℚ) : ℝ) := by
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
    have := log_bounds (h - 1)
    rw [Nat.sub_add_cancel (by have := (mem_Icc.1 hh).1; omega)] at this
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have n := rows_num
  rw [← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ), Rat.cast_add, Rat.cast_add] at n
  push_cast only [Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at n
  have := abs_le.1 H
  constructor <;> linarith [n.1, n.2]

-- The rows part for divisor 1 is near its logarithm sum with a small error.
theorem rows_error_bound (t : ℕ) (ht : 240 ≤ t) :
    |((coverSum 6 420 (rowsOnly tableWeight) 1 t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 60, ((rowLogCoeff 1 h : ℚ) : ℝ) * Real.log h| ≤
      3194 / 10 / t + 600000 / (t : ℝ) ^ 2 := by
  have c := one_check
  rw [error_sums_eq, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
  have h1 : ((tailError1 1 : ℚ) : ℝ) ≤ 3194 / 10 := by
    have : (errorNumerator1 1 : ℝ) ≤ 3194 * 17640000000 := by exact_mod_cast c.1
    unfold tailError1; push_cast; linarith
  have h2 : ((tailError2 1 : ℚ) : ℝ) ≤ 600000 := by
    have : (errorNumerator2 1 : ℝ) ≤ 600000 * 352800000000 := by exact_mod_cast c.2
    unfold tailError2; push_cast; linarith
  exact (rows_sharp_tail 1 t ht).trans (add_le_add (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right h2 (by positivity)))

-- Lower and upper bounds for the rows part of the first sum from 240 on.
/-- For `t ≥ 240` the value `F_1(t)` of the rows alone lies within `319.4 / t + 600000 / t^2` of `[0.9927319, 0.9927333]`. -/
theorem rows_bounds (t : ℕ) (ht : 240 ≤ t) :
    (9927319 / 10 ^ 7 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ coverSum 6 420 (rowsOnly tableWeight) 1 t ∧
    coverSum 6 420 (rowsOnly tableWeight) 1 t ≤ (9927333 / 10 ^ 7 : ℚ) + 3194 / 10 / t + 600000 / (t : ℚ) ^ 2 := by
  have h : ((9927319 / 10 ^ 7 - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((coverSum 6 420 (rowsOnly tableWeight) 1 t : ℚ) : ℝ) ∧
      ((coverSum 6 420 (rowsOnly tableWeight) 1 t : ℚ) : ℝ) ≤ ((9927333 / 10 ^ 7 + 3194 / 10 / t + 600000 / (t : ℚ) ^ 2 : ℚ) : ℝ) := by
    push_cast
    constructor <;> linarith [abs_le.1 (rows_error_bound t ht), rows_log_bounds]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end RowsTail

/-
Measured with `kernels.sh`; seconds and peak MiB; all four said yes.
  theorem                      con-ron      nanoda     leanchecker  lean4lean
  RowsTail.one_check (d = 1)  11 s 1230    5 s 560     6 s  312     7 s  712
  RowsTail.rows_bounds        60 s 2277   28 s 913    48 s 1401    37 s 1161
  ExactScan.divisor2                    44 s 1824   27 s 837    63 s 1232    76 s 1118
  ExactScan.divisor420                  66 s 1499   36 s 559    59 s  728    57 s  804
The d = 1 sums need one theorem, no blocks.
`periodPassShort`, `periodPass`, `periodPass_bridge`, `rangeSum` remain only because parts/SharpTableBound uses them. `periodPassShort` is read off `periodPass`:
as two plain `Finset` sums, `SharpTable.T0n_val` needed 98 s and 3547 MiB in con-ron (now 7 s, 109 MiB).
-/
end

section -- WindowCheckChain
-- The window checks of the first sum and the lemmas that chain them.


/-!
# Windows

`C(x) = ∑ 1 / j` over the `j ≤ x` prime to 420.  The band part of `F_1(t)` is `∑ c C(t / h)` over the jumps `c` at `h`,
so on a window `[a, b]` it lies between two sums that use only `C(a / h)` and `C(b / h)`.  `windowLoop` looks for the
windows itself: a window that passes makes the next one longer, one that fails makes it shorter.
-/

namespace WindowCheck
open Finset ExactScan
open GreedyCover (force force_eq)

noncomputable section

/-! ### One window -/

/-- `∑ c C(t / h)` over the jumps `(h, c)` -/
def jumpSum (L : List (ℕ × ℕ)) (t : ℕ) : ℚ := (L.map fun e => (e.2 : ℚ) * coprimeSum (t / e.1)).sum

theorem sumC_eq (f : ℕ → ℕ) (t : ℕ) : ∀ L r, sumCounts f t L r = r + (L.map fun e => e.2 * f (t / e.1)).sum := by
  intro L
  induction L with
  | nil => intro r; rfl
  | cons e L ih =>
    intro r
    have h : sumCounts f t (e :: L) r = force (t / e.1) fun x => force (r + e.2 * f x) (sumCounts f t L) := rfl
    rw [h, force_eq, force_eq, ih, List.map_cons, List.sum_cons, add_assoc]

theorem sum_lo {a t : ℕ} (h : a ≤ t) (L : List (ℕ × ℕ)) : (sumCounts (countLow (countBlocks 50 0)) a L 0 : ℚ) ≤ countScale * jumpSum L t := by
  rw [sumC_eq, zero_add]
  unfold jumpSum
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, mul_add]
    have h1 := (countLow_le (a / e.1)).trans (mul_le_mul_of_nonneg_left (coprimeSum_mono (Nat.div_le_div_right (c := e.1) h)) (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) e.2)
    linarith

theorem sum_hi {b t : ℕ} (h : t ≤ b) (L : List (ℕ × ℕ)) : countScale * jumpSum L t ≤ (sumCounts (countHigh (countBlocks 50 0)) b L 0 : ℚ) := by
  rw [sumC_eq, zero_add]
  unfold jumpSum
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, mul_add]
    have h1 := (mul_le_mul_of_nonneg_left (coprimeSum_mono (Nat.div_le_div_right (c := e.1) h)) (Nat.cast_nonneg _)).trans (le_countHigh (b / e.1))
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) e.2)
    linarith

/-- what a window gives: the sum over `U` and the row error stay below the sum over `L` -/
def Good (U L : List (ℕ × ℕ)) (K1 K2 t : ℕ) : Prop :=
  jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + 3194 / 10 / t + 600000 / (t : ℚ) ^ 2) ≤ jumpSum L t / 1000000 + (K2 : ℚ) / 10000000

theorem win_ok (U L : List (ℕ × ℕ)) (K1 K2 a b t : ℕ) (ha : 1 ≤ a) (hw : windowOk (countBlocks 50 0) U L K1 K2 a b = true)
    (hat : a ≤ t) (htb : t ≤ b) : Good U L K1 K2 t := by
  unfold windowOk at hw
  rw [Nat.ble_eq] at hw
  have hu := sum_hi htb U
  have hl := sum_lo hat L
  generalize sumCounts (countHigh (countBlocks 50 0)) b U 0 = X at *
  generalize sumCounts (countLow (countBlocks 50 0)) a L 0 = Y at *
  have hS : (0 : ℚ) < countScale := by norm_num [countScale]
  have hq : (0 : ℚ) < a := by exact_mod_cast ha
  have ht : (a : ℚ) ≤ t := by exact_mod_cast hat
  have hw' : (X : ℚ) * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + 3194000000 * a + 6000000000000) ≤
      Y * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a) := by exact_mod_cast hw
  have r1 : (3194 / 10 : ℚ) / t ≤ 3194 / 10 / a := div_le_div_of_nonneg_left (by norm_num) hq ht
  have r2 : (600000 : ℚ) / (t : ℚ) ^ 2 ≤ 600000 / (a : ℚ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hq.le ht 2)
  have h1 := (mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ 10000000 * a * a))
  have h2 := (mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℚ) ≤ 10000000 * a * a))
  have key : (jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + 3194 / 10 / a + 600000 / (a : ℚ) ^ 2)) ≤
      jumpSum L t / 1000000 + (K2 : ℚ) / 10000000 := by
    have hc : (0 : ℚ) < countScale * 1000000 * (10000000 * a * a) := by positivity
    refine le_of_mul_le_mul_left ?_ hc
    have e1 : (countScale : ℚ) * 1000000 * (10000000 * a * a) * (jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + 3194 / 10 / a + 600000 / (a : ℚ) ^ 2)) =
        countScale * jumpSum U t * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + 3194000000 * a + 6000000000000) := by field_simp; ring
    have e2 : (countScale : ℚ) * 1000000 * (10000000 * a * a) * (jumpSum L t / 1000000 + (K2 : ℚ) / 10000000) =
        countScale * jumpSum L t * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a) := by field_simp
    rw [e1, e2]
    linarith
  unfold Good
  linarith

theorem loop_ok (U L : List (ℕ × ℕ)) (K1 K2 A a0 : ℕ) : ∀ n a w, 1 ≤ a → (∀ t, a0 ≤ t → t < a → Good U L K1 K2 t) →
    windowLoop (countBlocks 50 0) U L K1 K2 A n a w = 1 → ∀ t, a0 ≤ t → t < A → Good U L K1 K2 t := by
  intro n
  induction n with
  | zero =>
    intro a w _ h hl t h1 h2
    have e : windowLoop (countBlocks 50 0) U L K1 K2 A 0 a w = cond (Nat.ble A a) 1 0 := rfl
    rw [e] at hl
    have := of_cond _ hl
    rw [Nat.ble_eq] at this
    exact h t h1 (by omega)
  | succ n ih =>
    intro a w ha h hl
    have e : windowLoop (countBlocks 50 0) U L K1 K2 A (n + 1) a w = force (cond (windowOk (countBlocks 50 0) U L K1 K2 a (a + w - 1)) 1 0) fun q =>
      cond (Nat.beq q 1) (force (a + w) fun a => force (w * 9 / 8) (windowLoop (countBlocks 50 0) U L K1 K2 A n a))
        (force (w * 3 / 4) (windowLoop (countBlocks 50 0) U L K1 K2 A n a)) := rfl
    rw [e, force_eq] at hl
    cases hw : windowOk (countBlocks 50 0) U L K1 K2 a (a + w - 1) with
    | true =>
      rw [hw] at hl
      refine ih (a + w) _ (by omega) (fun t h1 h2 => ?_) (by simp only [cond_true, show Nat.beq 1 1 = true from rfl, force_eq] at hl; exact hl)
      rcases Nat.lt_or_ge t a with h3 | h3
      · exact h t h1 h3
      · exact win_ok U L K1 K2 a _ t ha hw h3 (by omega)
    | false =>
      rw [hw] at hl
      exact ih a _ ha h (by simp only [cond_false, show Nat.beq 0 1 = false from rfl, force_eq] at hl; exact hl)

/-! ### The band part of `F_1` -/

def rowE : List (ℕ × ℕ) := (List.range 55).map fun i => (i + 6, columnJumps packedRows (i + 6))

-- A sum over band jumps equals the upward jumps minus the downward jumps.
theorem bandJumps_eq_updown {K : Type*} [Field K] [CharZero K] (f : ℕ → K) : ∀ (l : List (ℕ × ℕ)) (p a : ℕ), 0 < p → p + (l.map (·.1)).sum < 2 ^ 20 →
    (∀ b ∈ l, b.2 < 2 ^ 20) → a < 2 ^ 20 → ((bandJumps l p a).map fun e => (stepWeight e 1 : K) * f e.1).sum =
      (((jumpsUp l p a).map fun e => (e.2 : K) * f e.1).sum - ((jumpsDown l p a).map fun e => (e.2 : K) * f e.1).sum) / 1000000 := by
  intro l
  induction l with
  | nil =>
    intro p a hp h1 _ ha
    have e : bandJumps [] p a = [(p, Nat.shiftLeft (packJump p a 0) 80)] := rfl
    have e2 : jumpsUp [] p a = [] := rfl
    have e3 : jumpsDown [] p a = [(p, a)] := rfl
    rw [e, e2, e3]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [stepWeight_bandJumps p a 0 hp (by simpa using h1) ha (by norm_num)]
    push_cast; ring
  | cons b l ih =>
    intro p a hp h1 h2 ha
    obtain ⟨w, v⟩ := b
    have hv : v < 2 ^ 20 := h2 (w, v) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h1
    have e : bandJumps ((w, v) :: l) p a = (p, Nat.shiftLeft (packJump p a v) 80) :: bandJumps l (p + w) v := rfl
    have e2 : jumpsUp ((w, v) :: l) p a = cond (Nat.blt a v) ((p, v - a) :: jumpsUp l (p + w) v) (jumpsUp l (p + w) v) := rfl
    have e3 : jumpsDown ((w, v) :: l) p a = cond (Nat.blt v a) ((p, a - v) :: jumpsDown l (p + w) v) (jumpsDown l (p + w) v) := rfl
    rw [e, e2, e3, List.map_cons, List.sum_cons, stepWeight_bandJumps p a v hp (by omega) ha hv,
      ih (p + w) v (by omega) (by omega) (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) hv]
    rcases lt_trichotomy a v with h | h | h
    · rw [show Nat.blt a v = true by rwa [Nat.blt_eq], show Nat.blt v a = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]
      simp only [cond_true, cond_false, List.map_cons, List.sum_cons, Nat.cast_sub h.le]; push_cast; ring
    · subst h
      rw [show Nat.blt a a = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]
      simp only [cond_false]; push_cast; ring
    · rw [show Nat.blt v a = true by rwa [Nat.blt_eq], show Nat.blt a v = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]
      simp only [cond_true, cond_false, List.map_cons, List.sum_cons, Nat.cast_sub h.le]; push_cast; ring

theorem rowE_rep (g : ℕ) (hg : g ∣ 420) (s : ℕ) :
    rowsOnly tableWeight g s = (rowE.map fun e => if e.1 ≤ s then stepWeight e g else 0).sum := by
  have hr := row_sum g (mem_divs g hg) s 55 le_rfl
  have e : (rowE.map fun e => if e.1 ≤ s then stepWeight e g else 0).sum = (weightMillionths g (min s 60) : ℚ) / 10 ^ 6 := by
    unfold rowE; rw [List.map_map]; exact hr
  rw [e]
  unfold rowsOnly tableWeight
  split_ifs with h
  · rw [show min s 60 = s by omega]; norm_num
  · rw [show min s 60 = 60 by omega, weight_middle g 60 le_rfl (Or.inr (by norm_num))]; simp

theorem one_band (e : ℕ × ℕ) (hz : ∀ g ∈ tableDivisors, g ≠ 1 → stepWeight e g = 0) (n : ℕ) :
    ∑ j ∈ Icc 1 n, stepWeight e (Nat.gcd (1 * j) 420) / j = stepWeight e 1 * coprimeSum n := by
  induction n with
  | zero => simp [coprimeSum, coprimeTerm]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, show coprimeSum (n + 1) = coprimeSum n + coprimeTerm (n + 1) from sum_range_succ _ _, one_mul (n + 1), mul_add (stepWeight e 1)]
    congr 1
    unfold coprimeTerm
    by_cases h : Nat.gcd (n + 1) 420 = 1
    · rw [if_pos h, h]; ring
    · rw [if_neg h, hz _ (mem_divs _ (Nat.gcd_dvd_right _ _)) h]; simp

-- The first sum is the rows part plus the band part.
theorem coverSum_split (t : ℕ) : coverSum 6 420 tableWeight 1 t = coverSum 6 420 (rowsOnly tableWeight) 1 t + (jumpSum upJumps t - jumpSum downJumps t) / 1000000 := by
  have hE : exactEnds = rowE ++ bandJumps weightBands 210 0 := rfl
  have h6 : ∀ e ∈ rowE, 6 ≤ e.1 := fun e he => (exactEnds_bounded e (by rw [hE]; exact List.mem_append_left _ he)).1
  rw [coverSum_table_eq, coverSum_eq_stepSum (rowsOnly tableWeight) rowE h6 rowE_rep 1 t]
  unfold stepSum
  rw [hE, List.map_append, List.sum_append]
  congr 1
  have h := bandJumps_eq_updown (fun h => coprimeSum (t / h)) weightBands 210 0 (by norm_num) bands_small.1 bands_small.2 (by norm_num)
  simp only [Rat.cast_id] at h
  refine Eq.trans ?_ h
  congr 1
  apply List.map_congr_left
  intro e he
  have hz : ∀ g ∈ tableDivisors, g ≠ 1 → stepWeight e g = 0 := by
    intro g hg h1
    have h := bandCheck_true
    unfold bandCheck at h
    rw [forceL_eq] at h
    have h := List.all_eq_true.1 (List.all_eq_true.1 (of_cond _ h) e he) g hg
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    simp [stepWeight, ExactScan.val, h.resolve_left h1]
  exact one_band e hz _

/-! ### The two bounds -/

-- Says that the first sum has its lower bound from 1950000 up to A.
/-- `F_1 ≥ 1` on `[1950000, A)` -/
def Low (A : ℕ) : Prop := ∀ t, 1950000 ≤ t → t < A → Good downJumps upJumps 10000000 9927319 t
-- Says that the first sum stays below 1.0013 from 540006 up to A.
/-- `F_1 ≤ 1.0013` on `[540006, A)` -/
def Capped (A : ℕ) : Prop := ∀ t, 540006 ≤ t → t < A → Good upJumps downJumps 9927333 10013000 t

-- The chain of lower window checks starts with an empty range.
theorem Low.start : Low 1950000 := fun t h1 h2 => by omega
-- The chain of upper window checks starts with an empty range.
theorem Capped.start : Capped 540006 := fun t h1 h2 => by omega

theorem tab_run (k : List ℕ → ℕ) : buildTable 50 0 0 k = k (countBlocks 50 0) := buildTable_eq 50 0 k

-- One checked link extends the lower bound.
theorem Low.go {a : ℕ} (h : Low a) (n w : ℕ) {A : ℕ} (hc : (Nat.beq (checkLow n a w A) 1 && Nat.ble 1 a) = true := by decide +kernel) : Low A := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  unfold checkLow at hc
  rw [forceL_eq, forceL_eq, tab_run] at hc
  exact loop_ok downJumps upJumps _ _ A _ n a w hc.2 h hc.1

-- One checked link extends the upper bound.
theorem Capped.go {a : ℕ} (h : Capped a) (n w : ℕ) {A : ℕ} (hc : (Nat.beq (checkHigh n a w A) 1 && Nat.ble 1 a) = true := by decide +kernel) : Capped A := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  unfold checkHigh at hc
  rw [forceL_eq, forceL_eq, tab_run] at hc
  exact loop_ok upJumps downJumps _ _ A _ n a w hc.2 h hc.1

-- The lower bound at any point of the covered range.
theorem Low.use {A : ℕ} (h : Low A) (t : ℕ) (h1 : 1950000 ≤ t) (h2 : t < A) : 1 ≤ coverSum 6 420 tableWeight 1 t := by
  have g := h t h1 h2
  have r := (RowsTail.rows_bounds t (by omega)).1
  unfold Good at g
  rw [coverSum_split]
  push_cast at g
  norm_num at g r ⊢
  linarith

-- The upper bound at any point of the covered range.
theorem Capped.use {A : ℕ} (h : Capped A) (t : ℕ) (h1 : 540006 ≤ t) (h2 : t < A) : coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 := by
  have g := h t h1 h2
  have r := (RowsTail.rows_bounds t (by omega)).2
  unfold Good at g
  rw [coverSum_split]
  push_cast at g
  norm_num at g r ⊢
  linarith

end
end WindowCheck

/-
Kernel runs on the window links and the table facts.
6 GB VM, one kernel at a time, nothing else running beside it; con-ron --verified --jobs=1; seconds and peak RSS in MiB,
library included. Every run listed here said yes (exit 0).

def (WindowCheckChain.)       con-ron          nanoda           leanchecker
perOk_all                   17 s   676       8 s   314       16 s   499
cntOk_true                   2 s    91       0 s    13        0 s    36
T2_zero                      5 s   573       2 s   220        4 s   404
link lowLink56 alone             58 s  4197      38 s  1521       51 s  3094    (first con-ron run: 150 s, 4196)
lowLink56 with lowLink1..lowLink55       1171 s  4206     790 s  1532       not run
highLink16 with highLink1..highLink15        466 s  3764     180 s  1322       not run
link lowLink57 alone             38 s  1947      21 s   723       not run

`link X alone` is `theorem link_X (h : Low a) : Low b := h.go n w` in a file of its own, with n, w, a, b as in the
chain: the same kernel step without the links before it.
All links are covered by con-ron and nanoda: lowLink1..lowLink56 (the run of lowLink56), lowLink57 (alone), highLink1..highLink16 (the run of
highLink16). leanchecker ran only on the table facts and on lowLink56 alone. lean4lean was not run.

What drives the cost (con-ron, links alone, MiB): the number of tries and the size of `t`, not the last number of
`go` and not the length of the interval. 60 tries: lowLink1 2213, lowLink20 3475, lowLink40 3869, lowLink55 4188, lowLink56 4196, highLink1 1437,
highLink10 3318, highLink15 3762. Fewer tries: lowLink57 (10) 1947, highLink16 (50) 3577. The peak levels off near 4.2 GB, and a chain
needs no more than its heaviest link (lowLink56 alone 4197, with its chain 4206).
Heaviest link: lowLink56 (60 tries at the largest `t`), picked by these measured links before the chain runs.
-/
end

section -- TableLogBounds
-- Bounds for the logarithm sum over the band points of table 4b.

/-!
# TableLogBounds

The log sum over the bands of table 4b.  `band_abel` sums by parts over the band list: with `v` the value from the
band point `p` on, `∑ (jump) log p = -a log p - ∑ v log ((p + w) / p)` (`a` the value before `p`), and each
`log ((p + w) / p)` comes from two terms of the odd series of `log_ratio_bound`, rounded to the unit `10^-12`.
`band_log_bounds` gives the log sum over the jump lists `upJumps` and `downJumps`.
-/
open Finset ExactScan WindowCheck
open SharpTail (log_ratio_bound)

namespace TableLog

def numU (a p : ℕ) : ℕ := 2 * p * (3 * (2 * a + p) ^ 2 + p ^ 2) * a * (2 * a + p) + 3 * p ^ 5
def numL (a p : ℕ) : ℤ :=
  2 * (p : ℤ) * (3 * (2 * (a : ℤ) + p) ^ 2 + (p : ℤ) ^ 2) * a * (2 * (a : ℤ) + p) - 3 * (p : ℤ) ^ 5
def denS (a p : ℕ) : ℕ := 3 * a * (2 * a + p) ^ 4

/-- `v log (b/a)` from above, times `10^12`, rounded up (`b = a + p`). -/
def ubt2 (v a p : ℕ) : ℕ := (v * numU a p * 10 ^ 12 + (denS a p - 1)) / denS a p
/-- `v log (b/a)` from below, times `10^12`, rounded down. -/
def lbt2 (v a p : ℕ) : ℤ := ((v : ℤ) * numL a p * 10 ^ 12) / (denS a p : ℤ)

theorem log_two (a p : ℕ) (ha : 0 < a) (hp : 0 < p) :
    (numL a p : ℝ) / (denS a p : ℝ) ≤ Real.log ((a + p : ℕ) : ℝ) - Real.log a ∧
    Real.log ((a + p : ℕ) : ℝ) - Real.log a ≤ (numU a p : ℝ) / (denS a p : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (0 : ℝ) < 2 * a + p := by linarith
  set y : ℝ := (p : ℝ) / (2 * a + p) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hq]; linarith
  have h := log_ratio_bound y hy0 hy1 2
  have e : (1 + y) / (1 - y) = (((a + p : ℕ) : ℝ)) / a := by
    rw [hy]; push_cast; field_simp; ring
  rw [e, Real.log_div (by positivity) haR.ne'] at h
  have hs : ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1) = y + y ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  have hs' : ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * i + 1) = y + y ^ 3 / 3 := by
    rw [← hs]
  rw [hs'] at h
  have h1 : (numU a p : ℝ) / (denS a p : ℝ) = 2 * (y + y ^ 3 / 3) + 2 * y ^ (2 * 2 + 1) / (1 - y) := by
    rw [hy]; unfold numU denS; push_cast; field_simp; ring
  have h2 : (numL a p : ℝ) / (denS a p : ℝ) = 2 * (y + y ^ 3 / 3) - 2 * y ^ (2 * 2 + 1) / (1 - y) := by
    rw [hy]; unfold numL denS; push_cast; field_simp; ring
  rw [h1, h2]
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

theorem log_step2 (v a p : ℕ) (ha : 0 < a) (hp : 0 < p) :
    (lbt2 v a p : ℝ) / 10 ^ 12 ≤ (v : ℝ) * (Real.log ((a + p : ℕ) : ℝ) - Real.log a) ∧
    (v : ℝ) * (Real.log ((a + p : ℕ) : ℝ) - Real.log a) ≤ (ubt2 v a p : ℝ) / 10 ^ 12 := by
  have H := log_two a p ha hp
  have hD : 0 < denS a p := by unfold denS; positivity
  have hDR : (0 : ℝ) < (denS a p : ℝ) := by exact_mod_cast hD
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  constructor
  · have h1 : lbt2 v a p * (denS a p : ℤ) ≤ (v : ℤ) * numL a p * 10 ^ 12 := by
      unfold lbt2
      exact Int.ediv_mul_le _ (by exact_mod_cast hD.ne')
    have h2 : ((lbt2 v a p : ℤ) : ℝ) * (denS a p : ℝ) ≤ (v : ℝ) * (numL a p : ℝ) * 10 ^ 12 := by
      exact_mod_cast h1
    have h3 : (lbt2 v a p : ℝ) / 10 ^ 12 ≤ (v : ℝ) * ((numL a p : ℝ) / (denS a p : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hDR]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left H.1 hv)
  · have h1 : v * numU a p * 10 ^ 12 ≤ denS a p * ubt2 v a p := by
      have e1 := Nat.div_add_mod (v * numU a p * 10 ^ 12 + (denS a p - 1)) (denS a p)
      have e2 := Nat.mod_lt (v * numU a p * 10 ^ 12 + (denS a p - 1)) hD
      unfold ubt2
      omega
    have h2 : (v : ℝ) * (numU a p : ℝ) * 10 ^ 12 ≤ (denS a p : ℝ) * (ubt2 v a p : ℝ) := by
      exact_mod_cast h1
    have h3 : (v : ℝ) * ((numU a p : ℝ) / (denS a p : ℝ)) ≤ (ubt2 v a p : ℝ) / 10 ^ 12 := by
      rw [mul_div_assoc', div_le_div_iff₀ hDR (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left H.2 hv).trans h3

/-- the integer sums: `p` the band point, the value `v` and the width `w` from the list. -/
def GsU : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, v) :: rest, p => ubt2 v p w + GsU rest (p + w)

def GsL : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (w, v) :: rest, p => lbt2 v p w + GsL rest (p + w)

def bands_pos : ∀ e ∈ weightBands, 0 < e.1 := by decide +kernel

/-- summation by parts over the band steps `bandJumps l p a` (`a` the value before `p`), times `10^6` -/
theorem band_abel : ∀ (l : List (ℕ × ℕ)) (p a : ℕ), 0 < p → (∀ e ∈ l, 0 < e.1) → p + (l.map (·.1)).sum < 2 ^ 20 →
    (∀ b ∈ l, b.2 < 2 ^ 20) → a < 2 ^ 20 →
    -(a : ℝ) * Real.log p - (GsU l p : ℝ) / 10 ^ 12 ≤ 10 ^ 6 * ((bandJumps l p a).map fun e => (stepWeight e 1 : ℝ) * Real.log e.1).sum ∧
    10 ^ 6 * ((bandJumps l p a).map fun e => (stepWeight e 1 : ℝ) * Real.log e.1).sum ≤ -(a : ℝ) * Real.log p - (GsL l p : ℝ) / 10 ^ 12 := by
  intro l
  induction l with
  | nil =>
    intro p a hp _ h1 _ ha
    have e : bandJumps [] p a = [(p, Nat.shiftLeft (packJump p a 0) 80)] := rfl
    rw [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, stepWeight_bandJumps p a 0 hp (by simpa using h1) ha (by norm_num)]
    simp only [GsU, GsL]
    push_cast
    constructor <;> linarith
  | cons b l ih =>
    obtain ⟨w, v⟩ := b
    intro p a hp hw h1 h2 ha
    have hv : v < 2 ^ 20 := h2 (w, v) List.mem_cons_self
    have hw0 : 0 < w := hw (w, v) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h1
    have e : bandJumps ((w, v) :: l) p a = (p, Nat.shiftLeft (packJump p a v) 80) :: bandJumps l (p + w) v := rfl
    have H := ih (p + w) v (by omega) (fun e he => hw e (List.mem_cons_of_mem _ he)) (by omega)
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) hv
    have S := log_step2 v p w hp hw0
    rw [e, List.map_cons, List.sum_cons, stepWeight_bandJumps p a v hp (by omega) ha hv]
    simp only [GsU, GsL]
    push_cast at H S ⊢
    constructor <;> nlinarith [H.1, H.2, S.1, S.2]

def band_numU : GsU weightBands 210 ≤ 33033291533289548 := by decide +kernel
def band_numL : 33033291314585286 ≤ GsL weightBands 210 := by decide +kernel

-- Bounds for the sum of jump times logarithm over all band points of table 4b.
/-- `∑ (jump) log h` over the band points lies in `[-33033.29153329, -33033.29131458]` (units of `10^-6`):
the jumps up and the jumps down. -/
theorem band_log_bounds :
    -(33033291533289548 / 10 ^ 12 : ℝ) ≤ (upJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum - (downJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum ∧
    (upJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum - (downJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum ≤ -(33033291314585286 / 10 ^ 12 : ℝ) := by
  have H := band_abel weightBands 210 0 (by norm_num) bands_pos bands_small.1 bands_small.2 (by norm_num)
  have e := bandJumps_eq_updown (fun h : ℕ => Real.log h) weightBands 210 0 (by norm_num) bands_small.1 bands_small.2 (by norm_num)
  have hU : (GsU weightBands 210 : ℝ) ≤ 33033291533289548 := by exact_mod_cast band_numU
  have hL : (33033291314585286 : ℝ) ≤ (GsL weightBands 210 : ℝ) := by exact_mod_cast band_numL
  unfold upJumps downJumps
  simp only [Nat.cast_zero, neg_zero, zero_mul, zero_sub] at H
  constructor <;> linarith [H.1, H.2, e]

end TableLog
end

section -- SharpTableBound
-- The sharp bound of the first sum of table 4b.

/-!
# The sharp bound of table 4b

`F_1 = coverSum 6 420 tableWeight 1` lies within `10912 / t + 18600000000 / t^2` of one constant `L ∈ [1.0002824120, 1.0002824145]`,
for every `t ≥ 1200000` (`sharp_table_bound`).  The rows part is `RowsTail.rows_error_bound`.  The band part is a sum of `c · C(t / h)`
over the jumps `c` at `h` (`WindowCheck.coverSum_split`), where `C(x)` is the sum of `1 / j` over the `j ≤ x` prime to 420.
`Cc_log_approx`: `C(t / h) = (8/35) log (t / h) + κ` up to `(53/35) h / t + (1249/35) (h / t)^2`, from the centred
running sums of the indicator of the numbers prime to 420 (`band_base`, `block_estimate`).  The jumps add up to zero, so `κ` and
`log t` cancel, and the logs of the jump points are summed by `TableLog.band_log_bounds`.
-/
open Finset WindowCheck ExactScan
open RowsTail (periodPassShort periodPass periodPassShort_eq periodPass_eq periodPass_bridge rangeSum rangeSum_eq)

namespace SharpTable

/-- indicator of `gcd k 420 = 1` -/
def ind (k : ℕ) : ℚ := if Nat.gcd k 420 = 1 then 1 else 0

def D0 (k : ℕ) : ℤ := if Nat.gcd k 420 = 1 then 1000000 else 0
def C0n : ℤ := rangeSum (fun j => D0 (j + 1)) 420
def T0n : ℤ := (periodPassShort D0 C0n 420).2
def B0n : ℤ := (periodPass D0 C0n T0n 420).2.2.1
def R0n : ℤ := (periodPass D0 C0n T0n 420).2.2.2

def C0n_val : C0n = 96000000 := by decide +kernel
def T0n_val : T0n = 20160000000 := by decide +kernel
def B0n_val : B0n = 246960000000 := by decide +kernel
def R0n_val : R0n = 3139920000000 := by decide +kernel

/-- the indicator has mean `8/35` over a period, its centred running sums stay within `7/5`, and theirs within `89/5` -/
theorem band_base :
    (8 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, ind k ∧
    (4 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (ind (j + 1) - 8 / 35) ∧
    (∀ x < 420, |(∑ j ∈ range x, (ind (j + 1) - 8 / 35)) - 4 / 35| ≤ 7 / 5) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (ind (i + 1) - 8 / 35)) - 4 / 35)| ≤ 89 / 5) := by
  have hC : C0n = ∑ j ∈ range 420, D0 (j + 1) := rangeSum_eq _ _
  have hT : T0n = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D0 (j + 1) - C0n) :=
    (periodPassShort_eq D0 C0n 420).2
  have p2 := periodPass_eq D0 C0n T0n 420
  have hd : ∀ k, ind k = (D0 k : ℚ) / 1000000 := by
    intro k; unfold ind D0; split_ifs <;> norm_num
  have H := periodPass_bridge D0 ind hd C0n T0n B0n R0n hC hT p2.2.2.1 p2.2.2.2
  have e1 : (C0n : ℚ) / 420000000 = 8 / 35 := by rw [C0n_val]; norm_num
  have e2 : (T0n : ℚ) / (420 * 420000000) = 4 / 35 := by rw [T0n_val]; norm_num
  have e3 : (B0n : ℚ) / (420 * 420000000) = 7 / 5 := by rw [B0n_val]; norm_num
  have e4 : (R0n : ℚ) / (420 * 420000000) = 89 / 5 := by rw [R0n_val]; norm_num
  simp only [e1, e2, e3, e4] at H
  exact H

theorem Cc_sub {K N : ℕ} (h : K ≤ N) : coprimeSum N - coprimeSum K = ∑ k ∈ Ioc K N, coprimeTerm k := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, ← ih, show coprimeSum (N + 1) = coprimeSum N + coprimeTerm (N + 1) from sum_range_succ _ _]
    ring

/-- `C(t / h)` against `(8/35) log (t / h)` and the value `C(N) - (8/35) log (N + 1/2)` far out -/
theorem Cc_tail (h t N : ℕ) (hh : 1 ≤ h) (ht : 4 * h ≤ t) (hN : t / h ≤ N) :
    |((coprimeSum (t / h) : ℚ) : ℝ) - 8 / 35 * Real.log ((t : ℝ) / h) -
        (((coprimeSum N : ℚ) : ℝ) - 8 / 35 * Real.log ((N : ℝ) + 1 / 2))| ≤
      53 / 35 * ((h : ℝ) / t) + 1249 / 35 * ((h : ℝ) / t) ^ 2 + 20 / ((N : ℝ) + 1) := by
  obtain ⟨b1, b2, b3, b4⟩ := band_base
  have hrd := SharpTail.period_reduce (fun k => (ind k : ℝ)) (8 / 35) (4 / 35) (7 / 5) (89 / 5) 420 (by norm_num)
    (fun k => by simp [ind, Nat.gcd_add_self_left])
    (by have := congrArg (fun r : ℚ => (r : ℝ)) b1; push_cast at this; exact this)
    (by have := congrArg (fun r : ℚ => (r : ℝ)) b2; push_cast at this; exact this)
    (fun x hx => by
      have h2 : (((|(∑ j ∈ range x, (ind (j + 1) - 8 / 35)) - 4 / 35| : ℚ)) : ℝ) ≤ ((7 / 5 : ℚ) : ℝ) := by
        exact_mod_cast b3 x hx
      push_cast at h2; exact h2)
    (fun x hx => by
      have h2 : ((|∑ j ∈ range x, ((∑ i ∈ range (j + 1), (ind (i + 1) - 8 / 35)) - 4 / 35)| : ℚ) : ℝ) ≤ ((89 / 5 : ℚ) : ℝ) := by
        exact_mod_cast b4 x hx
      push_cast at h2; exact h2)
  have hb := SharpTail.block_estimate (fun k => (ind k : ℝ)) (8 / 35) (4 / 35) (7 / 5) (89 / 5) hrd.1 hrd.2 h t hh ht N hN
  have hct : ∀ k, ((coprimeTerm k : ℚ) : ℝ) = (ind k : ℝ) / k := by
    intro k; unfold coprimeTerm ind; split_ifs <;> simp
  have hs : ((coprimeSum N : ℚ) : ℝ) - ((coprimeSum (t / h) : ℚ) : ℝ) = ∑ k ∈ Ioc (t / h) N, (ind k : ℝ) / k := by
    have := congrArg (fun r : ℚ => (r : ℝ)) (Cc_sub hN)
    push_cast at this
    simpa only [hct] using this
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 35)] at hb
  have e : ((coprimeSum (t / h) : ℚ) : ℝ) - 8 / 35 * Real.log ((t : ℝ) / h) -
      (((coprimeSum N : ℚ) : ℝ) - 8 / 35 * Real.log ((N : ℝ) + 1 / 2)) =
      -(∑ k ∈ Ioc (t / h) N, (ind k : ℝ) / k) - (-(8 / 35) * Real.log ((N : ℝ) + 1 / 2) +
        8 / 35 * Real.log t - 8 / 35 * Real.log h) := by
    rw [Real.log_div ht0.ne' hh0.ne', ← hs]; ring
  rw [e]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (89 / 5 : ℝ) / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ (89 / 5) / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) hN1 (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have h3 : (7 / 5 : ℝ) / ((N : ℝ) + 1) + (89 / 5) / ((N : ℝ) + 1) ≤ 20 / ((N : ℝ) + 1) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hN1.le
  have h4 : ((h : ℝ) / t) * (8 / 35 / 2 + 7 / 5) + ((h : ℝ) / t) ^ 2 * (3 * (8 / 35) / 8 + 2 * (89 / 5)) =
      53 / 35 * ((h : ℝ) / t) + 1249 / 35 * ((h : ℝ) / t) ^ 2 := by ring
  linarith

theorem Cc_log_approx : ∃ κ : ℝ, ∀ h t : ℕ, 1 ≤ h → 4 * h ≤ t →
    |((coprimeSum (t / h) : ℚ) : ℝ) - 8 / 35 * Real.log ((t : ℝ) / h) - κ| ≤
      53 / 35 * ((h : ℝ) / t) + 1249 / 35 * ((h : ℝ) / t) ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ N, a N = ((coprimeSum N : ℚ) : ℝ) - 8 / 35 * Real.log ((N : ℝ) + 1 / 2) :=
    ⟨_, fun _ => rfl⟩
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (100 / ε)
    refine ⟨M + 4, fun n hn => ?_⟩
    have k1 := Cc_tail 1 (M + 4) n le_rfl (by omega) (by simpa using hn)
    have k2 := Cc_tail 1 (M + 4) (M + 4) le_rfl (by omega) (by simp)
    simp only [Nat.div_one, Nat.cast_one, div_one] at k1 k2
    push_cast at k1 k2
    have hx : (1 : ℝ) / ((M : ℝ) + 4) < ε / 100 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hM
      nlinarith
    have hx0 : (0 : ℝ) < 1 / ((M : ℝ) + 4) := by positivity
    have hx4 : (1 : ℝ) / ((M : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
    have hn' : (M : ℝ) + 4 ≤ n := by exact_mod_cast hn
    have hxn : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 4) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hxm : 1 / (((M : ℝ) + 4) + 1) ≤ 1 / ((M : ℝ) + 4) := one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Real.dist_eq, ha, ha]
    push_cast
    generalize ((coprimeSum (M + 4) : ℚ) : ℝ) - 8 / 35 * Real.log ((M : ℝ) + 4) = Z at k1 k2
    generalize ((coprimeSum n : ℚ) : ℝ) - 8 / 35 * Real.log ((n : ℝ) + 1 / 2) = A at k1 ⊢
    generalize ((coprimeSum (M + 4) : ℚ) : ℝ) - 8 / 35 * Real.log ((M : ℝ) + 4 + 1 / 2) = B at k2 ⊢
    have key : |A - B| ≤ |Z - B| + |Z - A| := by
      have := abs_sub (Z - B) (Z - A)
      rwa [show Z - B - (Z - A) = A - B by ring] at this
    have e1 : 20 / ((n : ℝ) + 1) = 20 * (1 / ((n : ℝ) + 1)) := by ring
    have e2 : 20 / (((M : ℝ) + 4) + 1) = 20 * (1 / (((M : ℝ) + 4) + 1)) := by ring
    have hE : 53 / 35 * (1 / ((M : ℝ) + 4)) + 1249 / 35 * (1 / ((M : ℝ) + 4)) ^ 2 ≤ 11 * (1 / ((M : ℝ) + 4)) := by
      nlinarith
    linarith
  obtain ⟨κ, hκ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨κ, fun h t hh ht => ?_⟩
  have hf := (tendsto_const_nhds (x := ((coprimeSum (t / h) : ℚ) : ℝ) - 8 / 35 * Real.log ((t : ℝ) / h))).sub hκ |>.abs
  have hg := (tendsto_const_nhds (x := 53 / 35 * ((h : ℝ) / t) + 1249 / 35 * ((h : ℝ) / t) ^ 2)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 20)
  replace hg := by simpa using hg
  refine le_of_tendsto_of_tendsto hf hg (Filter.eventually_atTop.2 ⟨t, fun N hN => ?_⟩)
  have := Cc_tail h t N hh ht ((Nat.div_le_self t h).trans hN)
  simp only [ha]
  simpa only [div_eq_mul_inv] using this

/-- the band sum `jumpSum L t` of a list of jumps `(h, c)` against `(8/35) (log t - log h) + κ` -/
theorem S_approx (κ : ℝ) (t : ℕ) (ht : 0 < t)
    (hκ : ∀ h : ℕ, 1 ≤ h → 4 * h ≤ t → |((coprimeSum (t / h) : ℚ) : ℝ) - 8 / 35 * Real.log ((t : ℝ) / h) - κ| ≤
      53 / 35 * ((h : ℝ) / t) + 1249 / 35 * ((h : ℝ) / t) ^ 2) :
    ∀ L : List (ℕ × ℕ), (∀ e ∈ L, 1 ≤ e.1 ∧ 4 * e.1 ≤ t) →
    |((jumpSum L t : ℚ) : ℝ) - ((8 / 35 * Real.log t + κ) * (((L.map (·.2)).sum : ℕ) : ℝ) -
        8 / 35 * (L.map fun e => (e.2 : ℝ) * Real.log e.1).sum)| ≤
      53 / 35 * (((L.map fun e => e.2 * e.1).sum : ℕ) : ℝ) / t +
        1249 / 35 * (((L.map fun e => e.2 * e.1 ^ 2).sum : ℕ) : ℝ) / (t : ℝ) ^ 2 := by
  intro L
  induction L with
  | nil => intro _; simp [jumpSum]
  | cons e L ih =>
    intro hL
    have h1 := hL e List.mem_cons_self
    have H := hκ e.1 h1.1 h1.2
    have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    have heR : (0 : ℝ) < e.1 := by exact_mod_cast h1.1
    rw [Real.log_div htR.ne' heR.ne'] at H
    have hc : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
    have H2 : |(e.2 : ℝ) * (((coprimeSum (t / e.1) : ℚ) : ℝ) - 8 / 35 * (Real.log t - Real.log e.1) - κ)| ≤
        (e.2 : ℝ) * (53 / 35 * ((e.1 : ℝ) / t) + 1249 / 35 * ((e.1 : ℝ) / t) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left H hc
    have hS : ((jumpSum (e :: L) t : ℚ) : ℝ) = (e.2 : ℝ) * ((coprimeSum (t / e.1) : ℚ) : ℝ) + ((jumpSum L t : ℚ) : ℝ) := by
      unfold jumpSum; simp only [List.map_cons, List.sum_cons]; push_cast; rfl
    rw [show ((jumpSum (e :: L) t : ℚ) : ℝ) - ((8 / 35 * Real.log t + κ) * (((List.map (·.2) (e :: L)).sum : ℕ) : ℝ) -
        8 / 35 * (List.map (fun e => (e.2 : ℝ) * Real.log e.1) (e :: L)).sum) =
      (e.2 : ℝ) * (((coprimeSum (t / e.1) : ℚ) : ℝ) - 8 / 35 * (Real.log t - Real.log e.1) - κ) +
        (((jumpSum L t : ℚ) : ℝ) - ((8 / 35 * Real.log t + κ) * (((L.map (·.2)).sum : ℕ) : ℝ) -
        8 / 35 * (L.map fun e => (e.2 : ℝ) * Real.log e.1).sum)) by
      rw [hS]; simp only [List.map_cons, List.sum_cons]; push_cast; ring]
    refine (abs_add_le _ _).trans ((add_le_add H2 ih').trans_eq ?_)
    simp only [List.map_cons, List.sum_cons]; push_cast; ring

-- Kernels on `sharp_table_bound` with all it uses (export of 165 MB), each run alone, 6 GB VM:
--   kernel        seconds   peak MiB   answer
--   con-ron            66       2260   yes      (--verified --jobs=1)
--   nanoda             35        929   yes
--   leanchecker        64       1408   yes
--   lean4lean     not run
-- The first weighted sum of table 4b is close to one constant from 1200000 on.
/-- THE SHARP BOUND OF TABLE 4b: `F_1(t)` is within `10912 / t + 18600000000 / t^2` of one constant `L`. -/
def sharp_table_bound :
    ∃ L : ℝ, (10002824120 : ℝ) / 10 ^ 10 ≤ L ∧ L ≤ (10002824145 : ℝ) / 10 ^ 10 ∧ ∀ t : ℕ, 1200000 ≤ t →
      |((coverSum 6 420 tableWeight 1 t : ℚ) : ℝ) - L| ≤ (10912 : ℝ) / t + (18600000000 : ℝ) / (t : ℝ) ^ 2 := by
  obtain ⟨κ, hκ⟩ := Cc_log_approx
  have kc : (upJumps.map (·.2)).sum = (downJumps.map (·.2)).sum := by decide +kernel
  have ka : (upJumps.map fun e => e.2 * e.1).sum + (downJumps.map fun e => e.2 * e.1).sum = 6995019925 := by decide +kernel
  have kb : (upJumps.map fun e => e.2 * e.1 ^ 2).sum + (downJumps.map fun e => e.2 * e.1 ^ 2).sum = 519384733216313 := by
    decide +kernel
  have kr : ∀ e ∈ upJumps ++ downJumps, 1 ≤ e.1 ∧ 4 * e.1 ≤ 1200000 := by decide +kernel
  have ka' : (((upJumps.map fun e => e.2 * e.1).sum : ℕ) : ℝ) + (((downJumps.map fun e => e.2 * e.1).sum : ℕ) : ℝ) = 6995019925 := by
    exact_mod_cast ka
  have kb' : (((upJumps.map fun e => e.2 * e.1 ^ 2).sum : ℕ) : ℝ) + (((downJumps.map fun e => e.2 * e.1 ^ 2).sum : ℕ) : ℝ) =
      519384733216313 := by exact_mod_cast kb
  have kc' : (((upJumps.map (·.2)).sum : ℕ) : ℝ) = (((downJumps.map (·.2)).sum : ℕ) : ℝ) := by rw [kc]
  obtain ⟨hl, hu⟩ := TableLog.band_log_bounds
  obtain ⟨hrl, hru⟩ := RowsTail.rows_log_bounds
  refine ⟨-∑ h ∈ Icc 6 60, (RowsTail.rowLogCoeff 1 h : ℝ) * Real.log h -
    8 / 35 / 10 ^ 6 * ((upJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum - (downJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum),
    by linarith, by linarith, fun t ht => ?_⟩
  have ht0 : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast ht0
  have hk := S_approx κ t ht0 (fun h h1 h4 => hκ h t h1 h4)
  have hU := hk upJumps (fun e he => by have := kr e (List.mem_append_left _ he); omega)
  have hD := hk downJumps (fun e he => by have := kr e (List.mem_append_right _ he); omega)
  have hF : ((coverSum 6 420 tableWeight 1 t : ℚ) : ℝ) = ((coverSum 6 420 (rowsOnly tableWeight) 1 t : ℚ) : ℝ) +
      (((jumpSum upJumps t : ℚ) : ℝ) - ((jumpSum downJumps t : ℚ) : ℝ)) / 10 ^ 6 := by
    rw [coverSum_split]; push_cast; ring
  have hr := RowsTail.rows_error_bound t (by omega)
  generalize (((upJumps.map fun e => e.2 * e.1).sum : ℕ) : ℝ) = AU at *
  generalize (((downJumps.map fun e => e.2 * e.1).sum : ℕ) : ℝ) = AD at *
  generalize (((upJumps.map fun e => e.2 * e.1 ^ 2).sum : ℕ) : ℝ) = BU at *
  generalize (((downJumps.map fun e => e.2 * e.1 ^ 2).sum : ℕ) : ℝ) = BD at *
  generalize (((upJumps.map (·.2)).sum : ℕ) : ℝ) = countHigh at *
  generalize (((downJumps.map (·.2)).sum : ℕ) : ℝ) = CD at *
  generalize (upJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum = LU at *
  generalize (downJumps.map fun e => (e.2 : ℝ) * Real.log e.1).sum = LD at *
  generalize ((jumpSum upJumps t : ℚ) : ℝ) = SU at *
  generalize ((jumpSum downJumps t : ℚ) : ℝ) = SD at *
  generalize ((coverSum 6 420 (rowsOnly tableWeight) 1 t : ℚ) : ℝ) = R at *
  generalize ((coverSum 6 420 tableWeight 1 t : ℚ) : ℝ) = F at *
  generalize ∑ h ∈ Icc 6 60, (RowsTail.rowLogCoeff 1 h : ℝ) * Real.log h = Q at *
  have e1 : 53 / 35 * AU / t + 1249 / 35 * BU / (t : ℝ) ^ 2 + (53 / 35 * AD / t + 1249 / 35 * BD / (t : ℝ) ^ 2) =
      53 / 35 * 6995019925 / t + 1249 / 35 * 519384733216313 / (t : ℝ) ^ 2 := by
    rw [← ka', ← kb']; ring
  have a1 : (0 : ℝ) ≤ (10912 - (3194 / 10 + 53 / 35 * 6995019925 / 10 ^ 6)) / t := div_nonneg (by norm_num) htR.le
  have a2 : (0 : ℝ) ≤ (18600000000 - (600000 + 1249 / 35 * 519384733216313 / 10 ^ 6)) / (t : ℝ) ^ 2 :=
    div_nonneg (by norm_num) (by clear * -; positivity)
  have e2 : 3194 / 10 / (t : ℝ) + 600000 / (t : ℝ) ^ 2 + (53 / 35 * 6995019925 / t + 1249 / 35 * 519384733216313 / (t : ℝ) ^ 2) / 10 ^ 6 =
      10912 / t + 18600000000 / (t : ℝ) ^ 2 - ((10912 - (3194 / 10 + 53 / 35 * 6995019925 / 10 ^ 6)) / t +
        (18600000000 - (600000 + 1249 / 35 * 519384733216313 / 10 ^ 6)) / (t : ℝ) ^ 2) := by
    ring
  have hFL : F - (-Q - 8 / 35 / 10 ^ 6 * (LU - LD)) = (R + Q) + ((SU - ((8 / 35 * Real.log t + κ) * countHigh - 8 / 35 * LU)) -
      (SD - ((8 / 35 * Real.log t + κ) * CD - 8 / 35 * LD))) / 10 ^ 6 := by
    rw [hF]; linear_combination ((8 / 35 * Real.log t + κ) / 10 ^ 6) * kc'
  rw [hFL]
  obtain ⟨u1, u2⟩ := abs_le.1 hU
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  rw [abs_le]
  constructor <;> linarith

end SharpTable
end

section -- SplitWindowBound
-- The low jumps of the band part of the first sum, up to a zero of the band weight, against the sharp bound.

/-!
# Split bound

Take an initial part `l1` of `weightBands` that ends where the band weight falls to zero.  Its jumps up and its jumps down
add up to the same height, so `log t` and `κ` cancel (`S_approx`), and the logs of the jump points come from `band_abel`.
`split_part_bound` says that `jumpSum` of the up jumps of `l1` minus `jumpSum` of its down jumps is within
`(53/35) s1 / t + (1249/35) s2 / t^2` of a number read from `GsL` and `GsU`.  The window check then only has to
look at the jumps after the initial part.
-/
open Finset WindowCheck ExactScan SharpTable TableLog

namespace SplitWindow

/-- two jump lists of equal total height: the difference of their sums is the difference of their log sums, times `8/35`, up to the sharp error -/
theorem pair_approx (ulo dlo : List (ℕ × ℕ)) (t : ℕ) (ht : 0 < t) (hr : ∀ e ∈ ulo ++ dlo, 1 ≤ e.1 ∧ 4 * e.1 ≤ t)
    (hc : (ulo.map (·.2)).sum = (dlo.map (·.2)).sum) :
    |((jumpSum ulo t : ℚ) : ℝ) - ((jumpSum dlo t : ℚ) : ℝ) + 8 / 35 * ((ulo.map fun e => (e.2 : ℝ) * Real.log e.1).sum -
        (dlo.map fun e => (e.2 : ℝ) * Real.log e.1).sum)| ≤
      53 / 35 * ((((ulo.map fun e => e.2 * e.1).sum + (dlo.map fun e => e.2 * e.1).sum : ℕ)) : ℝ) / t +
        1249 / 35 * ((((ulo.map fun e => e.2 * e.1 ^ 2).sum + (dlo.map fun e => e.2 * e.1 ^ 2).sum : ℕ)) : ℝ) / (t : ℝ) ^ 2 := by
  obtain ⟨κ, hκ⟩ := Cc_log_approx
  have hk := S_approx κ t ht (fun h h1 h4 => hκ h t h1 h4)
  have hU := hk ulo (fun e he => hr e (List.mem_append_left _ he))
  have hD := hk dlo (fun e he => hr e (List.mem_append_right _ he))
  have hc' : (((ulo.map (·.2)).sum : ℕ) : ℝ) = (((dlo.map (·.2)).sum : ℕ) : ℝ) := by rw [hc]
  rw [hc'] at hU
  simp only [Nat.cast_add]
  obtain ⟨u1, u2⟩ := abs_le.1 hU
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have r1 : ∀ x y : ℝ, 53 / 35 * (x + y) / (t : ℝ) = 53 / 35 * x / t + 53 / 35 * y / t := fun x y => by ring
  have r2 : ∀ x y : ℝ, 1249 / 35 * (x + y) / (t : ℝ) ^ 2 = 1249 / 35 * x / (t : ℝ) ^ 2 + 1249 / 35 * y / (t : ℝ) ^ 2 :=
    fun x y => by ring
  rw [r1, r2, abs_le]
  constructor <;> linarith

/-- the log sums of the jumps of an initial part `l1` of the bands, from `band_abel` -/
theorem prefix_log (l1 l2 : List (ℕ × ℕ)) (h : weightBands = l1 ++ l2) :
    -(GsU l1 210 : ℝ) / 10 ^ 12 ≤ ((jumpsUp l1 210 0).map fun e => (e.2 : ℝ) * Real.log e.1).sum -
      ((jumpsDown l1 210 0).map fun e => (e.2 : ℝ) * Real.log e.1).sum ∧
    ((jumpsUp l1 210 0).map fun e => (e.2 : ℝ) * Real.log e.1).sum -
      ((jumpsDown l1 210 0).map fun e => (e.2 : ℝ) * Real.log e.1).sum ≤ -(GsL l1 210 : ℝ) / 10 ^ 12 := by
  have hp : ∀ e ∈ l1, 0 < e.1 := fun e he => bands_pos e (h ▸ List.mem_append_left _ he)
  have hs := bands_small
  rw [h, List.map_append, List.sum_append] at hs
  have hv : ∀ b ∈ l1, b.2 < 2 ^ 20 := fun b hb => hs.2 b (List.mem_append_left _ hb)
  have H := band_abel l1 210 0 (by norm_num) hp (by have := hs.1; omega) hv (by norm_num)
  have e := bandJumps_eq_updown (fun h : ℕ => Real.log h) l1 210 0 (by norm_num) (by have := hs.1; omega) hv (by norm_num)
  simp only [Nat.cast_zero, neg_zero, zero_mul, zero_sub] at H
  constructor <;> linarith [H.1, H.2, e]

/-- THE SPLIT BOUND: for the jumps of an initial part of the bands with equal up and down height, `jumpSum up - jumpSum down`
lies within `E(t)` of the window `[(8/35) GsL / 10^12, (8/35) GsU / 10^12]` -/
theorem split_part_bound (l1 l2 : List (ℕ × ℕ)) (h : weightBands = l1 ++ l2) (t : ℕ) (ht : 0 < t)
    (hr : ∀ e ∈ jumpsUp l1 210 0 ++ jumpsDown l1 210 0, 1 ≤ e.1 ∧ 4 * e.1 ≤ t)
    (hc : ((jumpsUp l1 210 0).map (·.2)).sum = ((jumpsDown l1 210 0).map (·.2)).sum) :
    (8 : ℝ) / 35 * (GsL l1 210 : ℝ) / 10 ^ 12 - (53 / 35 * (((((jumpsUp l1 210 0).map fun e => e.2 * e.1).sum +
        ((jumpsDown l1 210 0).map fun e => e.2 * e.1).sum : ℕ)) : ℝ) / t +
      1249 / 35 * (((((jumpsUp l1 210 0).map fun e => e.2 * e.1 ^ 2).sum + ((jumpsDown l1 210 0).map fun e => e.2 * e.1 ^ 2).sum : ℕ)) : ℝ) / (t : ℝ) ^ 2)
      ≤ ((jumpSum (jumpsUp l1 210 0) t : ℚ) : ℝ) - ((jumpSum (jumpsDown l1 210 0) t : ℚ) : ℝ) ∧
    ((jumpSum (jumpsUp l1 210 0) t : ℚ) : ℝ) - ((jumpSum (jumpsDown l1 210 0) t : ℚ) : ℝ) ≤
    (8 : ℝ) / 35 * (GsU l1 210 : ℝ) / 10 ^ 12 + (53 / 35 * (((((jumpsUp l1 210 0).map fun e => e.2 * e.1).sum +
        ((jumpsDown l1 210 0).map fun e => e.2 * e.1).sum : ℕ)) : ℝ) / t +
      1249 / 35 * (((((jumpsUp l1 210 0).map fun e => e.2 * e.1 ^ 2).sum + ((jumpsDown l1 210 0).map fun e => e.2 * e.1 ^ 2).sum : ℕ)) : ℝ) / (t : ℝ) ^ 2) := by
  have A := pair_approx _ _ t ht hr hc
  have B := prefix_log l1 l2 h
  obtain ⟨a1, a2⟩ := abs_le.1 A
  obtain ⟨b1, b2⟩ := B
  constructor <;> linarith

end SplitWindow
end

section -- SplitWindowChain
-- The window check with a split: the jumps up to a zero of the band weight by the sharp bound, the others by windows.

/-!
# Split window chain

The window check of `WindowCheckChain` on the jumps after the initial part `weightBands.take (m + 1)` only (the initial part ends in a
band of weight zero).  The jumps of the initial part go through the sharp bound of SplitWindowBound; its error and the log part
of the initial part are added to the constants `R1`, `R2` and `K1` or `K2`.  The bridge to `Good` is in SplitWindowBridge.
-/
open Finset WindowCheck ExactScan SharpTable TableLog
open GreedyCover (force force_eq)

namespace SplitWindow

noncomputable section

/-- the jumps of the first `m` bands, and the jumps after the zero band that follows them -/
def loUp (m : ℕ) : List (ℕ × ℕ) := jumpsUp (weightBands.take m) 210 0
def loDown (m : ℕ) : List (ℕ × ℕ) := jumpsDown (weightBands.take m) 210 0
def hiUp (m : ℕ) : List (ℕ × ℕ) := jumpsUp (weightBands.drop (m + 1)) (210 + ((weightBands.take (m + 1)).map (·.1)).sum) 0
def hiDown (m : ℕ) : List (ℕ × ℕ) := jumpsDown (weightBands.drop (m + 1)) (210 + ((weightBands.take (m + 1)).map (·.1)).sum) 0
def sumOne (m : ℕ) : ℕ := ((loUp m).map fun e => e.2 * e.1).sum + ((loDown m).map fun e => e.2 * e.1).sum
def sumTwo (m : ℕ) : ℕ := ((loUp m).map fun e => e.2 * e.1 ^ 2).sum + ((loDown m).map fun e => e.2 * e.1 ^ 2).sum
/-- the constants of the window check that carry the error of the low jumps -/
def rowOne (m : ℕ) : ℕ := 3194000000 + (106 * sumOne m + 6) / 7
def rowTwo (m : ℕ) : ℕ := 6000000000000 + (2498 * sumTwo m + 6) / 7
def lowGain (m : ℕ) : ℕ := ((8 * GsL (weightBands.take m) 210) / (35 * 10 ^ 11)).toNat
def capLoss (m : ℕ) : ℕ := (8 * GsU (weightBands.take m) 210 + (35 * 10 ^ 11 - 1)) / (35 * 10 ^ 11)

/-- the facts about the split that the kernel checks once: the lists fit together, the heights are equal, the jumps are far below `a` -/
def splitOk (m a : ℕ) : Bool := decide (upJumps = loUp m ++ hiUp m ∧ downJumps = loDown m ++ hiDown m ∧
  ((loUp m).map (·.2)).sum = ((loDown m).map (·.2)).sum ∧ (∀ e ∈ loUp m ++ loDown m, 1 ≤ e.1 ∧ 4 * e.1 ≤ a) ∧
  0 ≤ GsL (weightBands.take m) 210)

/-- the window test with the constants `R1`, `R2` in place of the fixed ones -/
def windowOkS (countBlocks : List ℕ) (U L : List (ℕ × ℕ)) (K1 K2 R1 R2 a b : ℕ) : Bool :=
  Nat.ble (sumCounts (countHigh countBlocks) b U 0 * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + R1 * a + R2))
    (sumCounts (countLow countBlocks) a L 0 * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a))

/-- the window loop with growth `33/32` after a window that passes -/
def windowLoopS (countBlocks : List ℕ) (U L : List (ℕ × ℕ)) (K1 K2 R1 R2 A n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => cond (Nat.ble A a) 1 0) (fun _ ih a w =>
    force (cond (windowOkS countBlocks U L K1 K2 R1 R2 a (a + w - 1)) 1 0) fun q =>
      cond (Nat.beq q 1) (force (a + w) fun a => force (w * 33 / 32) (ih a)) (force (w * 3 / 4) (ih a))) n

/-- what a window gives, with the constants `R1`, `R2` -/
def GoodS (U L : List (ℕ × ℕ)) (K1 K2 R1 R2 t : ℕ) : Prop :=
  jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + (R1 : ℚ) / (10000000 * t) + (R2 : ℚ) / (10000000 * (t : ℚ) ^ 2)) ≤
    jumpSum L t / 1000000 + (K2 : ℚ) / 10000000

theorem win_okS (U L : List (ℕ × ℕ)) (K1 K2 R1 R2 a b t : ℕ) (ha : 1 ≤ a) (hw : windowOkS (countBlocks 50 0) U L K1 K2 R1 R2 a b = true)
    (hat : a ≤ t) (htb : t ≤ b) : GoodS U L K1 K2 R1 R2 t := by
  unfold windowOkS at hw
  rw [Nat.ble_eq] at hw
  have hu := sum_hi htb U
  have hl := sum_lo hat L
  generalize sumCounts (countHigh (countBlocks 50 0)) b U 0 = X at *
  generalize sumCounts (countLow (countBlocks 50 0)) a L 0 = Y at *
  have hS : (0 : ℚ) < countScale := by norm_num [countScale]
  have hq : (0 : ℚ) < a := by exact_mod_cast ha
  have ht : (a : ℚ) ≤ t := by exact_mod_cast hat
  have hw' : (X : ℚ) * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + R1 * a + R2) ≤
      Y * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a) := by exact_mod_cast hw
  have r1 : (R1 : ℚ) / (10000000 * t) ≤ R1 / (10000000 * a) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
  have r2 : (R2 : ℚ) / (10000000 * (t : ℚ) ^ 2) ≤ R2 / (10000000 * (a : ℚ) ^ 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith [pow_le_pow_left₀ hq.le ht 2])
  have h1 := (mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ 10000000 * a * a))
  have h2 := (mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℚ) ≤ 10000000 * a * a))
  have key : (jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + R1 / (10000000 * a) + R2 / (10000000 * (a : ℚ) ^ 2))) ≤
      jumpSum L t / 1000000 + (K2 : ℚ) / 10000000 := by
    have hc : (0 : ℚ) < countScale * 1000000 * (10000000 * a * a) := by positivity
    refine le_of_mul_le_mul_left ?_ hc
    have e1 : (countScale : ℚ) * 1000000 * (10000000 * a * a) * (jumpSum U t / 1000000 + ((K1 : ℚ) / 10000000 + R1 / (10000000 * a) + R2 / (10000000 * (a : ℚ) ^ 2))) =
        countScale * jumpSum U t * (10000000 * a * a) + countScale * 1000000 * (K1 * a * a + R1 * a + R2) := by field_simp
    have e2 : (countScale : ℚ) * 1000000 * (10000000 * a * a) * (jumpSum L t / 1000000 + (K2 : ℚ) / 10000000) =
        countScale * jumpSum L t * (10000000 * a * a) + countScale * 1000000 * (K2 * a * a) := by field_simp
    rw [e1, e2]
    linarith
  unfold GoodS
  linarith

theorem loop_okS (U L : List (ℕ × ℕ)) (K1 K2 R1 R2 A s0 : ℕ) : ∀ n a w, 1 ≤ a → (∀ t, s0 ≤ t → t < a → GoodS U L K1 K2 R1 R2 t) →
    windowLoopS (countBlocks 50 0) U L K1 K2 R1 R2 A n a w = 1 → ∀ t, s0 ≤ t → t < A → GoodS U L K1 K2 R1 R2 t := by
  intro n
  induction n with
  | zero =>
    intro a w _ h hl t h1 h2
    have e : windowLoopS (countBlocks 50 0) U L K1 K2 R1 R2 A 0 a w = cond (Nat.ble A a) 1 0 := rfl
    rw [e] at hl
    have := of_cond _ hl
    rw [Nat.ble_eq] at this
    exact h t h1 (by omega)
  | succ n ih =>
    intro a w ha h hl
    have e : windowLoopS (countBlocks 50 0) U L K1 K2 R1 R2 A (n + 1) a w = force (cond (windowOkS (countBlocks 50 0) U L K1 K2 R1 R2 a (a + w - 1)) 1 0) fun q =>
      cond (Nat.beq q 1) (force (a + w) fun a => force (w * 33 / 32) (windowLoopS (countBlocks 50 0) U L K1 K2 R1 R2 A n a))
        (force (w * 3 / 4) (windowLoopS (countBlocks 50 0) U L K1 K2 R1 R2 A n a)) := rfl
    rw [e, force_eq] at hl
    cases hw : windowOkS (countBlocks 50 0) U L K1 K2 R1 R2 a (a + w - 1) with
    | true =>
      rw [hw] at hl
      refine ih (a + w) _ (by omega) (fun t h1 h2 => ?_) (by simp only [Bool.cond_true, show Nat.beq 1 1 = true from rfl, force_eq] at hl; exact hl)
      rcases Nat.lt_or_ge t a with h3 | h3
      · exact h t h1 h3
      · exact win_okS U L K1 K2 R1 R2 a _ t ha hw h3 (by omega)
    | false =>
      rw [hw] at hl
      exact ih a _ ha h (by simp only [Bool.cond_false, show Nat.beq 0 1 = false from rfl, force_eq] at hl; exact hl)

/-- the jump sum of a joined list is the sum of the two jump sums -/
theorem jumpSum_append (L1 L2 : List (ℕ × ℕ)) (t : ℕ) : jumpSum (L1 ++ L2) t = jumpSum L1 t + jumpSum L2 t := by
  unfold jumpSum; rw [List.map_append, List.sum_append]

end
end SplitWindow

/-
MEASURED (t30, one machine, `Kernel.whnf` of the loops, new = windowLoopS with growth 33/32, old = windowLoop with 9/8;
seconds = kernel time of one link, table included; m = the zero band that ends the initial part, H = its place;
the table alone costs 1.3 to 3 s per link and varies with the load of the machine).
Low bound, same start and same number of tries n, reached end, seconds, seconds per unit of log t without the table:
  a = 2,000,000 (n 40, w 2000):  old 2,070,672  7.3 s  170 | m 6 (H 225) 2,079,240 6.6 s 126 | m 26 (H 295) 2,074,131 6.5 s 131 | m 54 (H 370) 2,070,344 6.0 s 125
  a = 4,000,000 (n 30, w 6000):  old 4,072,656  7.6 s  265 | m 20 (H 275) 4,098,059 8.3 s 289 | m 54 4,116,806 6.0 s 165 | m 98 (H 540) 4,095,258 4.8 s 150 | m 126 (H 720) 4,080,310 4.2 s 147
  a = 30,000,000 (n 30 old, 12 new): old 31,024,718 16.9 s (table 4.9) | m 706, 810 (H 46,519), 898 all 36,767,428 in 3.1 s (table 3.2): the checks cost almost nothing
Gain per unit of log t: about 1.35 near 2M (best m 26 to 54; m 54 stalls from 1,950,000), 1.6 to 1.8 at 4M (best m 98 to 126),
more than 30 at 30M (every check is cheap: the jumps with h > 46,519 only read the short table).  Stop rule (1.3 at all three places) NOT met.
Widest window that passes (grid step 12 %), old | split: 2.5M: 1973 | m 6 1762, m 54 none; 3M: 4363 | m 54 4887; 6M: 6130 | m 98 8612, m 181 7689, m 535 none;
10M: 13,552 | m 98 21,324, m 181 29,959, m 535 none; 20M: 33,555 | m 181 83,081, m 535 205,706, m 706 183,666; 30M: 50,000 | m 535 392,000, m 810 684,500.
Reading: the error 1.514 s1 / t of the initial part (s1 = sumOne m) is paid out of the slack, so H must grow with t; near 2M to 3M the slack is
too small and the gain is only 1.1 to 1.4.  m 181 from 6M, m 535 from 20M, m 810 from 25M are safe.
Cap, a = 2,300,000 (n 20, w 50,000): old 2,436,256 3.8 s | m 198 (H 1,200) 2,711,996 2.5 s (m 535 fails here).
Trial links (proved, in /work/build): extend_low m 26 n 60 w 2000 from 1,950,000 to 2,070,701: kernel 7.1 s (old Low.start.go 60 2000 to 2,059,610: 7.9 s);
extend_low m 810 n 20 w 700000 from 30,000,000 to 40,310,042: 2.5 s (old .go 60 50000 from 30M to 32,153,355: 16.5 s);
extend_cap m 198 n 20 w 50000 from 2,300,000 to 2,711,996: 2.5 s (old .go 20 50000 to 2,436,256: 3.8 s).
Other kernels, the heaviest new link (first one, 60 tries): con-ron 59 s 2444 MiB, nanoda 32 s 879 MiB, leanchecker 52 s 1608 MiB; the 30M link and the cap link: con-ron 38 s, 1414 and 1376 MiB (the library included).
Next step (t24): links m 26 up to 4M, m 98 to 126 from 3M to 8M, m 181 to 20M, m 535 to 30M, m 810 to 40.3M, start w near the widths above (33/32 grows slowly: start with a big w, 3/4 shrinks).
-/
end

section -- SplitWindowBridge
-- The bridge from the split window check to the bounds of the first sum, and the theorems that extend a range.
open Finset WindowCheck ExactScan SharpTable TableLog
open GreedyCover (force force_eq)

namespace SplitWindow
noncomputable section

/-- Plain real arithmetic: the low jumps by the sharp bound and the high jumps by the window give the wanted bound. -/
theorem bridge_real (t Dl Ul Dh Uh G A A' B B' R1 R2 s1 s2 : ℝ) (ht : 0 < t)
    (hg : 35 * 10 ^ 11 * (A' - B' - (A - B)) ≤ 8 * G) (h1 : 7 * 3194000000 + 106 * s1 ≤ 7 * R1)
    (h2 : 7 * 6000000000000 + 2498 * s2 ≤ 7 * R2)
    (S : 8 / 35 * G / 10 ^ 12 - (53 / 35 * s1 / t + 1249 / 35 * s2 / t ^ 2) ≤ Ul - Dl)
    (H : Dh / 1000000 + (A / 10000000 + R1 / (10000000 * t) + R2 / (10000000 * t ^ 2)) ≤ Uh / 1000000 + B / 10000000) :
    (Dl + Dh) / 1000000 + (A' / 10000000 + 3194 / 10 / t + 600000 / t ^ 2) ≤ (Ul + Uh) / 1000000 + B' / 10000000 := by
  have m1 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 ht.le)
  have m2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t⁻¹)
  simp only [div_eq_mul_inv, mul_inv, inv_pow] at *
  generalize t⁻¹ = x at *
  linarith

/-- The facts of a checked split that both bridges use: the list equations, the row constants and the sharp bound. -/
theorem split_facts (m a t : ℕ) (hok : splitOk m a = true) (hat : a ≤ t) (ha : 1 ≤ a) :
    jumpSum downJumps t = jumpSum (loDown m) t + jumpSum (hiDown m) t ∧ jumpSum upJumps t = jumpSum (loUp m) t + jumpSum (hiUp m) t ∧
    (7 : ℝ) * 3194000000 + 106 * (sumOne m : ℕ) ≤ 7 * (rowOne m : ℕ) ∧ (7 : ℝ) * 6000000000000 + 2498 * (sumTwo m : ℕ) ≤ 7 * (rowTwo m : ℕ) ∧
    (lowGain m : ℝ) * (35 * 10 ^ 11) ≤ 8 * (GsL (weightBands.take m) 210 : ℝ) ∧
    (8 : ℝ) / 35 * (GsL (weightBands.take m) 210 : ℝ) / 10 ^ 12 - (53 / 35 * (sumOne m : ℕ) / t + 1249 / 35 * (sumTwo m : ℕ) / (t : ℝ) ^ 2) ≤
      ((jumpSum (loUp m) t : ℚ) : ℝ) - ((jumpSum (loDown m) t : ℚ) : ℝ) ∧
    ((jumpSum (loUp m) t : ℚ) : ℝ) - ((jumpSum (loDown m) t : ℚ) : ℝ) ≤ 8 / 35 * (GsU (weightBands.take m) 210 : ℝ) / 10 ^ 12 +
      (53 / 35 * (sumOne m : ℕ) / t + 1249 / 35 * (sumTwo m : ℕ) / (t : ℝ) ^ 2) := by
  unfold splitOk at hok
  obtain ⟨hU, hD, hc, hr, hg⟩ := of_decide_eq_true hok
  have S := split_part_bound (weightBands.take m) (weightBands.drop m) (List.take_append_drop _ _).symm t (by omega)
    (fun e he => ⟨(hr e he).1, by have := (hr e he).2; omega⟩) hc
  refine ⟨by rw [hD, jumpSum_append], by rw [hU, jumpSum_append], ?_, ?_, ?_, S.1, S.2⟩
  · have : 7 * 3194000000 + 106 * sumOne m ≤ 7 * rowOne m := by unfold rowOne; omega
    exact_mod_cast this
  · have : 7 * 6000000000000 + 2498 * sumTwo m ≤ 7 * rowTwo m := by unfold rowTwo; omega
    exact_mod_cast this
  · have : ((lowGain m : ℕ) : ℤ) * (35 * 10 ^ 11) ≤ 8 * GsL (weightBands.take m) 210 := by unfold lowGain; omega
    exact_mod_cast this

/-- The lower bound on all the jumps, from the window check on the high jumps. -/
theorem split_low_good (m a t : ℕ) (hok : splitOk m a = true) (hat : a ≤ t) (ha : 1 ≤ a)
    (hS : GoodS (hiDown m) (hiUp m) 10000000 (9927319 + lowGain m) (rowOne m) (rowTwo m) t) :
    Good downJumps upJumps 10000000 9927319 t := by
  obtain ⟨hD, hU, h1, h2, hg, S, -⟩ := split_facts m a t hok hat ha
  have hS' := (Rat.cast_le (K := ℝ)).2 hS
  push_cast at hS'
  unfold Good
  rw [hD, hU, ← Rat.cast_le (K := ℝ)]
  push_cast
  exact bridge_real t _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast (by omega : 0 < t)) (by linarith) h1 h2 S hS'

/-- The cap on all the jumps, from the window check on the high jumps. -/
theorem split_cap_good (m a t : ℕ) (hok : splitOk m a = true) (hat : a ≤ t) (ha : 1 ≤ a)
    (hS : GoodS (hiUp m) (hiDown m) (9927333 + capLoss m) 10013000 (rowOne m) (rowTwo m) t) :
    Good upJumps downJumps 9927333 10013000 t := by
  obtain ⟨hD, hU, h1, h2, -, -, S⟩ := split_facts m a t hok hat ha
  have hS' := (Rat.cast_le (K := ℝ)).2 hS
  push_cast at hS'
  have hl : 8 * (GsU (weightBands.take m) 210 : ℝ) ≤ (capLoss m : ℝ) * (35 * 10 ^ 11) := by
    have : 8 * GsU (weightBands.take m) 210 ≤ capLoss m * (35 * 10 ^ 11) := by unfold capLoss; omega
    exact_mod_cast this
  unfold Good
  rw [hD, hU, ← Rat.cast_le (K := ℝ)]
  push_cast
  refine bridge_real t _ _ _ _ (-(GsU (weightBands.take m) 210 : ℝ)) _ _ _ _ _ _ _ _ (by exact_mod_cast (by omega : 0 < t)) (by linarith) h1 h2 ?_ hS'
  linarith

/-- The check of the lower bound: the window loop on the high jumps of the split at `m`. -/
def checkSplitLow (m n a w A : ℕ) : ℕ := forceL (fun P => forceL (fun N => buildTable 50 0 0 fun cb =>
  windowLoopS cb N P 10000000 (9927319 + lowGain m) (rowOne m) (rowTwo m) A n a w) (hiDown m)) (hiUp m)

/-- The check of the cap: the window loop on the high jumps of the split at `m`. -/
def checkSplitCap (m n a w A : ℕ) : ℕ := forceL (fun P => forceL (fun N => buildTable 50 0 0 fun cb =>
  windowLoopS cb P N (9927333 + capLoss m) 10013000 (rowOne m) (rowTwo m) A n a w) (hiDown m)) (hiUp m)

/-- One kernel check extends the lower bound from `[a0, a)` to `[a0, A)`, for any start `a0`. -/
theorem extend_low {a0 a : ℕ} (h : ∀ t, a0 ≤ t → t < a → Good downJumps upJumps 10000000 9927319 t) (m n w A : ℕ)
    (hc : (Nat.beq (checkSplitLow m n a w A) 1 && Nat.ble 1 a && splitOk m a) = true := by decide +kernel) :
    ∀ t, a0 ≤ t → t < A → Good downJumps upJumps 10000000 9927319 t := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  unfold checkSplitLow at h1
  rw [forceL_eq, forceL_eq, tab_run] at h1
  have g := loop_okS _ _ _ _ _ _ A a n a w h2 (fun t h1 h2 => by omega) h1
  intro t ht1 ht2
  rcases Nat.lt_or_ge t a with h4 | h4
  · exact h t ht1 h4
  · exact split_low_good m a t h3 h4 h2 (g t h4 ht2)

/-- One kernel check extends the cap from `[a0, a)` to `[a0, A)`, for any start `a0`. -/
theorem extend_cap {a0 a : ℕ} (h : ∀ t, a0 ≤ t → t < a → Good upJumps downJumps 9927333 10013000 t) (m n w A : ℕ)
    (hc : (Nat.beq (checkSplitCap m n a w A) 1 && Nat.ble 1 a && splitOk m a) = true := by decide +kernel) :
    ∀ t, a0 ≤ t → t < A → Good upJumps downJumps 9927333 10013000 t := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  unfold checkSplitCap at h1
  rw [forceL_eq, forceL_eq, tab_run] at h1
  have g := loop_okS _ _ _ _ _ _ A a n a w h2 (fun t h1 h2 => by omega) h1
  intro t ht1 ht2
  rcases Nat.lt_or_ge t a with h4 | h4
  · exact h t ht1 h4
  · exact split_cap_good m a t h3 h4 h2 (g t h4 ht2)

/-- The lower bound of the first sum at any point of a covered range. -/
theorem use_low {a0 A : ℕ} (h : ∀ t, a0 ≤ t → t < A → Good downJumps upJumps 10000000 9927319 t) (ha : 1950000 ≤ a0)
    (t : ℕ) (h1 : a0 ≤ t) (h2 : t < A) : 1 ≤ coverSum 6 420 tableWeight 1 t := by
  have g := h t h1 h2
  have r := (RowsTail.rows_bounds t (by omega)).1
  unfold Good at g
  rw [coverSum_split]
  push_cast at g
  norm_num at g r ⊢
  linarith

/-- The upper bound of the first sum at any point of a covered range. -/
theorem use_cap {a0 A : ℕ} (h : ∀ t, a0 ≤ t → t < A → Good upJumps downJumps 9927333 10013000 t) (ha : 540006 ≤ a0)
    (t : ℕ) (h1 : a0 ≤ t) (h2 : t < A) : coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 := by
  have g := h t h1 h2
  have r := (RowsTail.rows_bounds t (by omega)).2
  unfold Good at g
  rw [coverSum_split]
  push_cast at g
  norm_num at g r ⊢
  linarith

end
end SplitWindow
end

section -- SplitLowLink1
-- Link file 1 of the lower window checks with the split check, for the first sum from 1950000 on.


namespace SplitWindow
open WindowCheck

-- Link 1 of the lower window checks: the lower bound holds from 1950000 up to 2139268.
theorem lowSplit1 : Low 2139268 := extend_low Low.start 20 86 1862 _
-- Link 2 of the lower window checks: the lower bound holds from 1950000 up to 2284371.
theorem lowSplit2 : Low 2284371 := extend_low lowSplit1 20 82 2995 _
-- Link 3 of the lower window checks: the lower bound holds from 1950000 up to 2375541.
theorem lowSplit3 : Low 2375541 := extend_low lowSplit2 8 70 2246 _
-- Link 4 of the lower window checks: the lower bound holds from 1950000 up to 2451674.
theorem lowSplit4 : Low 2451674 := extend_low lowSplit3 8 72 2707 _
-- Link 5 of the lower window checks: the lower bound holds from 1950000 up to 2504689.
theorem lowSplit5 : Low 2504689 := extend_low lowSplit4 8 67 1102 _

end SplitWindow
end

section -- SplitLowLink2
-- Link file 2 of the lower window checks with the split check, for the first sum from 1950000 on.

namespace SplitWindow
open WindowCheck

-- Link 6 of the lower window checks: the lower bound holds from 1950000 up to 2583396.
theorem lowSplit6 : Low 2583396 := extend_low lowSplit5 8 65 1349 _
-- Link 7 of the lower window checks: the lower bound holds from 1950000 up to 2693916.
theorem lowSplit7 : Low 2693916 := extend_low lowSplit6 8 59 936 _
-- Link 8 of the lower window checks: the lower bound holds from 1950000 up to 2786306.
theorem lowSplit8 : Low 2786306 := extend_low lowSplit7 8 64 2822 _
-- Link 9 of the lower window checks: the lower bound holds from 1950000 up to 2844651.
theorem lowSplit9 : Low 2844651 := extend_low lowSplit8 8 56 561 _
-- Link 10 of the lower window checks: the lower bound holds from 1950000 up to 3055673.
theorem lowSplit10 : Low 3055673 := extend_low lowSplit9 76 98 1128 _

end SplitWindow
end

section -- SplitLowLink3
-- Link file 3 of the lower window checks with the split check, for the first sum from 1950000 on.

namespace SplitWindow
open WindowCheck

-- Link 11 of the lower window checks: the lower bound holds from 1950000 up to 3382316.
theorem lowSplit11 : Low 3382316 := extend_low lowSplit10 91 105 3398 _
-- Link 12 of the lower window checks: the lower bound holds from 1950000 up to 3699850.
theorem lowSplit12 : Low 3699850 := extend_low lowSplit11 98 99 1296 _
-- Link 13 of the lower window checks: the lower bound holds from 1950000 up to 4104769.
theorem lowSplit13 : Low 4104769 := extend_low lowSplit12 126 117 7347 _
-- Link 14 of the lower window checks: the lower bound holds from 1950000 up to 4598234.
theorem lowSplit14 : Low 4598234 := extend_low lowSplit13 126 107 4492 _
-- Link 15 of the lower window checks: the lower bound holds from 1950000 up to 5632678.
theorem lowSplit15 : Low 5632678 := extend_low lowSplit14 181 133 4842 _

end SplitWindow
end

section -- SplitLowLink4
-- Link file 4 of the lower window checks with the split check, for the first sum from 1950000 on.

namespace SplitWindow
open WindowCheck

-- Link 16 of the lower window checks: the lower bound holds from 1950000 up to 6707945.
theorem lowSplit16 : Low 6707945 := extend_low lowSplit15 200 129 11176 _
-- Link 17 of the lower window checks: the lower bound holds from 1950000 up to 8623381.
theorem lowSplit17 : Low 8623381 := extend_low lowSplit16 200 108 15892 _
-- Link 18 of the lower window checks: the lower bound holds from 1950000 up to 10784162.
theorem lowSplit18 : Low 10784162 := extend_low lowSplit17 200 84 24883 _
-- Link 19 of the lower window checks: the lower bound holds from 1950000 up to 13192301.
theorem lowSplit19 : Low 13192301 := extend_low lowSplit18 200 64 26869 _
-- The end of the lower chain (link 20): the first sum has its lower bound from 1950000 up to 40410520.
theorem lower_windows : Low 40410520 := extend_low lowSplit19 535 142 68812 _

/-- The first sum is at least 1 at every `t` of the lower chain, from 1950000 up to 40410520. -/
theorem lower_windows_sum (t : ℕ) (h1 : 1950000 ≤ t) (h2 : t < 40410520) : 1 ≤ coverSum 6 420 tableWeight 1 t :=
  lower_windows.use t h1 h2

end SplitWindow
end

section -- TableExcessBound
-- The first sum of table 4b is above 1 with a known excess for large values.

/-!
# TableExcessBound

From the sharp bound of table 4b (`SharpTable.sharp_table_bound`): `F_1 ≥ 1` from `t = 40300000` on (`first_sum_ge_one`), and for
each `n ≥ 10^7` one rational `eps ∈ [2824/10^7, 2825/10^7]` with `F_1(6n) ≤ 1 + eps + 1872/n` and
`1 + eps - 3640 a/n ≤ F_1(6n/a)` for `1 ≤ a ≤ n` (`first_sum_excess`, with the finite check `SmallTableCheck` up to `40300000` as hypothesis).
-/
open Finset

-- The first weighted sum is at least 1 from 40,300,000 on.
/-- `F_1 ≥ 1` from `t = 40300000` on. -/
theorem first_sum_ge_one (t : ℕ) (ht : 40300000 ≤ t) : 1 ≤ coverSum 6 420 tableWeight 1 t := by
  obtain ⟨L, h1, -, hF⟩ := SharpTable.sharp_table_bound
  have H := abs_le.1 (hF t (by omega))
  have htr : (40300000 : ℝ) ≤ t := by exact_mod_cast ht
  have a1 : (10912 : ℝ) / t ≤ 10912 / 40300000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : (18600000000 : ℝ) / (t : ℝ) ^ 2 ≤ 18600000000 / 40300000 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have hn : (1 : ℝ) + (10912 / 40300000 + 18600000000 / 40300000 ^ 2) ≤ 10002824120 / 10 ^ 10 := by norm_num
  have : (1 : ℝ) ≤ ((coverSum 6 420 tableWeight 1 t : ℚ) : ℝ) := by linarith [H.1]
  exact_mod_cast this

/-! ## The excess of the first sum around the limit of its sharp tail -/

/-- the abstract core: `F` is any function with a two-sided sharp tail around `L ∈ [1.0002824120, 1.0002824145]` -/
theorem eps_core (F : ℕ → ℚ) (L : ℝ) (hL1 : (10002824120 : ℝ) / 10 ^ 10 ≤ L)
    (hL2 : L ≤ (10002824145 : ℝ) / 10 ^ 10)
    (hF : ∀ t : ℕ, 1200000 ≤ t → |((F t : ℚ) : ℝ) - L| ≤ (10912 : ℝ) / t + (18600000000 : ℝ) / (t : ℝ) ^ 2)
    (n : ℕ) (hn : 10 ^ 7 ≤ n) :
    ∃ eps : ℚ, (2824 : ℚ) / 10 ^ 7 ≤ eps ∧ eps ≤ (2825 : ℚ) / 10 ^ 7 ∧
      F (6 * n) ≤ 1 + eps + 1872 / n ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ n → 40268000 ≤ 6 * n / a →
        1 + eps - 3640 * (a : ℚ) / n ≤ F (6 * n / a)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ n → 6 * n / a < 40268000 → eps ≤ 3640 * (a : ℚ) / n) := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < 1000 * n := by positivity
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊(L - 1) * (1000 * n)⌋ := ⟨_, rfl⟩
  have hz1 : (z : ℝ) ≤ (L - 1) * (1000 * n) := by rw [hz]; exact Int.floor_le _
  have hz2 : (L - 1) * (1000 * n) < z + 1 := by rw [hz]; exact Int.lt_floor_add_one _
  obtain ⟨eps, heps⟩ : ∃ eps : ℚ, eps = (z : ℚ) / (1000 * n) := ⟨_, rfl⟩
  have hec : (eps : ℝ) = (z : ℝ) / (1000 * n) := by rw [heps]; push_cast; ring
  have he1 : (eps : ℝ) ≤ L - 1 := by
    rw [hec, div_le_iff₀ hN0]; linarith
  have he2 : L - 1 < (eps : ℝ) + 1 / (1000 * n) := by
    rw [hec, ← add_div, lt_div_iff₀ hN0]; linarith
  have hsmall : (1 : ℝ) / (1000 * n) ≤ 1 / 10 ^ 10 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hlo : (2824 : ℝ) / 10 ^ 7 ≤ eps := by linarith
  have hhi : (eps : ℝ) ≤ (2825 : ℝ) / 10 ^ 7 := by linarith
  refine ⟨eps, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((2824 : ℚ) / 10 ^ 7 : ℚ) ≤ eps := by
      have h : (((2824 : ℚ) / 10 ^ 7 : ℚ) : ℝ) ≤ (eps : ℝ) := by push_cast; exact hlo
      exact_mod_cast h
    exact this
  · have h : (eps : ℝ) ≤ (((2825 : ℚ) / 10 ^ 7 : ℚ) : ℝ) := by push_cast; exact hhi
    exact_mod_cast h
  · -- (ii)
    have H := abs_le.1 (hF (6 * n) (by omega))
    have hc : ((6 * n : ℕ) : ℝ) = 6 * n := by push_cast; ring
    rw [hc] at H
    have hu : (1 : ℝ) / n ≤ 1 / 10 ^ 7 := one_div_le_one_div_of_le (by norm_num) hnR
    have hu0 : (0 : ℝ) < 1 / n := by positivity
    have e1 : (10912 : ℝ) / (6 * n) = (10912 / 6) * (1 / n) := by field_simp
    have e2 : (18600000000 : ℝ) / (6 * n) ^ 2 = (18600000000 / 36 * (1 / n)) * (1 / n) := by
      field_simp; norm_num
    have e3 : (1 : ℝ) / (1000 * n) = (1 / 1000) * (1 / n) := by field_simp
    have e4 : (1872 : ℝ) / n = 1872 * (1 / n) := by ring
    have k1 : ((18600000000 : ℝ) / 36 * (1 / n)) ≤ 52 := by nlinarith
    have k2 : ((18600000000 : ℝ) / 36 * (1 / n)) * (1 / n) ≤ 52 * (1 / n) :=
      mul_le_mul_of_nonneg_right k1 hu0.le
    have : (((F (6 * n) : ℚ) : ℝ)) ≤ ((1 + eps + 1872 / n : ℚ) : ℝ) := by
      rw [e1, e2] at H
      rw [e3] at he2
      push_cast
      rw [e4]
      linarith [H.2]
    exact_mod_cast this
  · -- (iii)
    intro a ha1 han ht
    have H := abs_le.1 (hF (6 * n / a) (by omega))
    set t' := 6 * n / a with ht'
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
    have htR : (40268000 : ℝ) ≤ t' := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t' := by linarith
    have hlt : 6 * n < a * (t' + 1) := by
      have := Nat.lt_mul_div_succ (6 * n) (show 0 < a by omega)
      rw [ht']; exact this
    have hltR : (6 : ℝ) * n < a * (t' + 1) := by exact_mod_cast hlt
    -- error ≤ 11374 / t'
    have g1 : (18600000000 : ℝ) / (t' : ℝ) ^ 2 ≤ 462 / t' := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      nlinarith
    have g2 : (10912 : ℝ) / t' + 462 / t' = 11374 / t' := by ring
    have g3 : (11374 : ℝ) / t' ≤ 3640 * a / n := by
      rw [div_le_div_iff₀ ht0 hn0]
      have : (a : ℝ) * 1 ≤ a * t' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have : ((1 + eps - 3640 * (a : ℚ) / n : ℚ) : ℝ) ≤ ((F t' : ℚ) : ℝ) := by
      have := H.1
      push_cast
      linarith
    exact_mod_cast this
  · -- small t'
    intro a ha1 han ht
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have ht' : 6 * n / a + 1 ≤ 40268000 := by omega
    have hlt : 6 * n < a * (6 * n / a + 1) := Nat.lt_mul_div_succ (6 * n) (show 0 < a by omega)
    have hlt2 : 6 * n < a * 40268000 :=
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left a ht')
    have hlt2R : (6 : ℝ) * n < a * 40268000 := by exact_mod_cast hlt2
    have : (eps : ℝ) ≤ ((3640 * (a : ℚ) / n : ℚ) : ℝ) := by
      push_cast
      rw [le_div_iff₀ hn0]
      nlinarith
    exact_mod_cast this

-- The statement that the first weighted sum is at least 1 from 6 to 40,300,000.
/-- the finite table check (step 3 premise; NOT proved in any file yet) -/
def SmallTableCheck : Prop := ∀ t : ℕ, 6 ≤ t → t ≤ 40300000 → 1 ≤ coverSum 6 420 tableWeight 1 t

-- A lower bound with a positive excess for the first sum at the points 6n/a.
/-- `F_1(6n/a)` is at least `1 + eps - 3640 a / n` for `1 ≤ a ≤ n`, with bounds for `eps`, given the finite check `SmallTableCheck`. -/
theorem first_sum_excess (hSmall : SmallTableCheck) (n : ℕ) (hn : 10 ^ 7 ≤ n) :
    ∃ eps : ℚ, (2824 : ℚ) / 10 ^ 7 ≤ eps ∧ eps ≤ (2825 : ℚ) / 10 ^ 7 ∧
      coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + eps + 1872 / n ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → 1 + eps - 3640 * (a : ℚ) / n ≤ coverSum 6 420 tableWeight 1 (6 * n / a) := by
  obtain ⟨L, hL1, hL2, hLt⟩ := SharpTable.sharp_table_bound
  obtain ⟨eps, h1, h2, h3, h4, h5⟩ := eps_core (coverSum 6 420 tableWeight 1) L hL1 hL2 hLt n hn
  refine ⟨eps, h1, h2, h3, fun a ha1 han => ?_⟩
  by_cases ht : 40268000 ≤ 6 * n / a
  · exact h4 a ha1 han ht
  · have ht' : 6 * n / a < 40268000 := by omega
    have hge : 6 ≤ 6 * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    have := hSmall (6 * n / a) hge (by omega)
    have := h5 a ha1 han ht'
    linarith
end

section -- SmallJoinAll
-- The join of all checks of the first sum up to 40,300,000.

/-!
The sum `F_1(t)` of table 4b is at least 1 for every `t` from 6 to 40,300,000.
This file joins the joint scan (small `t`) with the windows (large `t`), for the close of the proof above that range.
-/

-- The first weighted sum is at least 1 for every t from 6 to 40,300,000.
/-- `F_1(t) ≥ 1` for `6 ≤ t ≤ 40,300,000`, the statement `SmallTableCheck`.
The joint scan reaches `t = 1,958,405` and the windows start at `t = 1,950,000`. -/
theorem small_join_all : SmallTableCheck := by
  intro t h6 ht
  rcases Nat.lt_or_ge t 1950000 with h | h
  · exact JointScan.first_sum_at_least_one t h6 (by omega)
  · exact SplitWindow.lower_windows_sum t h (by omega)
end

section -- SplitHighLink1
-- The upper window checks with the split check: the first sum stays below 1.0013 from 1950000 up to 12088807.

namespace SplitWindow
open WindowCheck

/-- `F_1 ≤ 1.0013` on `[1950000, A)`; below 1950000 the joint scan proves the bound. -/
def CappedAfterScan (A : ℕ) : Prop := ∀ t, 1950000 ≤ t → t < A → Good upJumps downJumps 9927333 10013000 t
-- The chain starts with an empty range.
theorem cappedStart : CappedAfterScan 1950000 := fun t h1 h2 => by omega
-- Link 1 of the upper window checks.
theorem highSplit1 : CappedAfterScan 5190533 := extend_cap cappedStart 200 100 12124 _
-- The end of the upper chain (link 2).
theorem upper_windows : CappedAfterScan 12088807 := extend_cap highSplit1 634 31 135086 _

/-- The first sum is at most 1.0013 at every `t` of the upper chain, from 1950000 up to 12088807. -/
theorem upper_windows_sum (t : ℕ) (h1 : 1950000 ≤ t) (h2 : t < 12088807) : coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 :=
  use_cap upper_windows (by norm_num) t h1 h2

end SplitWindow
end

section -- FirstSumCap
-- The upper bound 1.0013 of the first sum from 540006 to 12088807.

/-!
Below 1950000 the bound comes from the joint scan, from there on from the split window checks.
-/

/-- `F_1(t) ≤ 1.0013` for `540006 ≤ t < 12088807`, the excess the claim uses up to `n = 2000000`. -/
theorem first_sum_cap (t : ℕ) (h1 : 540006 ≤ t) (h2 : t < 12088807) :
    coverSum 6 420 tableWeight 1 t ≤ 10013 / 10000 := by
  rcases Nat.lt_or_ge t 1950000 with h | h
  · exact JointScan.first_sum_at_most_cap t h1 (by omega)
  · exact SplitWindow.upper_windows_sum t h h2
end

section -- DivisorScanFinish
-- How a finished scan of one divisor gives its bound for all values.


/-!
# `F_d ≥ 1` for every divisor `d ≠ 1` of 420 (table 4b)

The exact scan up to `M = 1024 K + 5`, then `|F_d(t) - L| ≤ E / t` for the rest, with `E` from `sharp_tail_bound` (`RowsTailBound`).
-/

namespace ExactScan
open GreedyCover (force force_eq)
open RowsTail (errorNumerator1 errorNumerator2 tailError1 tailError2 rowLogCoeff rows_sharp_tail error_sums error_sums_eq)

-- Says that the weighted sum of the divisor d is at least 1 from 6 on.
def AtLeastOne (d : ℕ) : Prop := ∀ t, 6 ≤ t → 1 ≤ coverSum 6 420 tableWeight d t

/-- for `d ≠ 1` the weights vanish from step 60 on, so the rows part is all of `F_d` -/
theorem rows_eq_F (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (t : ℕ) : coverSum 6 420 (rowsOnly tableWeight) d t = coverSum 6 420 tableWeight d t := by
  unfold coverSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : Nat.gcd (d * j) 420 ≠ 1 := fun h => hd1 (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd (dvd_mul_right d j) hd))
  unfold rowsOnly
  split_ifs with h
  · rfl
  · unfold tableWeight
    rw [weight_middle _ _ (by omega) (Or.inl hg)]
    simp

/-- the sharp tail for the divisor `d`: `F_d` is within `e / t` of a limit, from `M` on -/
theorem tail_limit (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (M : ℕ) (hM : 240 ≤ M) (e : ℝ)
    (he : (tailError1 d : ℝ) + (tailError2 d : ℝ) / M ≤ e) :
    ∃ L : ℝ, ∀ t : ℕ, M ≤ t → |((coverSum 6 420 tableWeight d t : ℚ) : ℝ) - L| ≤ e / t := by
  refine ⟨-∑ h ∈ Finset.Icc (6 : ℕ) 60, ((rowLogCoeff d h : ℚ) : ℝ) * Real.log h, fun t ht => ?_⟩
  have h1 := rows_sharp_tail d t (by omega)
  rw [rows_eq_F d hd hd1] at h1
  have hM0 : (0 : ℝ) < M := by
    have : (240 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hMt : (M : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hM0 hMt
  have E2nn : 0 ≤ ((tailError2 d : ℚ) : ℝ) := by clear * -; unfold RowsTail.tailError2; positivity
  have h2 : ((tailError2 d : ℚ) : ℝ) / (t : ℝ) ^ 2 ≤ ((tailError2 d : ℚ) : ℝ) / M / t := by
    rw [div_div]
    exact div_le_div_of_nonneg_left E2nn (by positivity) (by nlinarith)
  calc |((coverSum 6 420 tableWeight d t : ℚ) : ℝ) - -∑ h ∈ Finset.Icc (6 : ℕ) 60, ((rowLogCoeff d h : ℚ) : ℝ) * Real.log h|
      = |((coverSum 6 420 tableWeight d t : ℚ) : ℝ) + ∑ h ∈ Finset.Icc (6 : ℕ) 60, ((rowLogCoeff d h : ℚ) : ℝ) * Real.log h| := by
        rw [sub_neg_eq_add]
    _ ≤ _ := h1
    _ ≤ ((tailError1 d : ℚ) : ℝ) / t + ((tailError2 d : ℚ) : ℝ) / M / t := by linarith
    _ = (((tailError1 d : ℚ) : ℝ) + ((tailError2 d : ℚ) : ℝ) / M) / t := by ring
    _ ≤ e / t := div_le_div_of_nonneg_right he ht0.le

/-- the value `u` after the scan, with `M` the end of the scan: is `u` more than `1 + e / M + e / (M + 1)` for the error
`e = E1 + E2 / M` of `tail_limit`, where `E1 = e1 / 176400000000` and `E2 = e2 / 352800000000` -/
def tailChk (d u M : ℕ) : Bool :=
  force u fun u => force M fun M => force (352800000000 * M * M * (M + 1)) fun q => error_sums d fun e1 e2 =>
      Nat.blt 0 u && Nat.ble 240 M && Nat.ble (ONE * (q + (2 * M * e1 + e2) * (2 * M + 1))) (u * q)

/-- scan `k` more blocks from `v`, then test the value at the end of the scan -/
def chk (d K v k : ℕ) : Bool := tailChk d (go d k K v) (1024 * (K + k) + 5)

-- A long enough exact scan and a tail bound give the lower bound 1 for all t from 6 on.
def CoverRun.finishBound {d K v : ℕ} (h : CoverRun d K v) (k : ℕ) (hd : d ∣ 420 := by decide) (hd1 : d ≠ 1 := by decide) (hc : chk d K v k = true := by decide +kernel) : AtLeastOne d := by
  intro t h6
  unfold chk at hc
  generalize hu : ExactScan.go d k K v = u at hc
  generalize hM : 1024 * (K + k) + 5 = M at hc
  unfold tailChk at hc
  rw [force_eq, force_eq, force_eq, error_sums_eq] at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq] at hc
  have h2 := h.go k (v' := u) (by rw [hu, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact ⟨rfl, hc.1.1⟩)
  have hv := h2.2
  have hn := hc.2
  have h240 := hc.1.2
  rw [← coverSum_table_eq, hM] at hv
  rcases Nat.lt_or_ge M t with ht | ht
  · have hM1 : 1 ≤ M := by omega
    have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    set e1 := errorNumerator1 d with h1
    set e2 := errorNumerator2 d with h2'
    set ee : ℝ := ((2 * M * e1 + e2 : ℕ) : ℝ) / (352800000000 * M) with hee
    have hE : ((tailError1 d : ℚ) : ℝ) + ((tailError2 d : ℚ) : ℝ) / M ≤ ee := by
      unfold RowsTail.tailError1 RowsTail.tailError2
      rw [← h1, ← h2', hee]
      push_cast
      refine le_of_eq ?_
      field_simp; ring
    obtain ⟨L, hL⟩ := tail_limit d hd hd1 M h240 ee hE
    have a := (abs_le.1 (hL t (by omega))).1
    have b := (abs_le.1 (hL M le_rfl)).2
    have ee0 : 0 ≤ ee := by clear * -; positivity
    have ht1 : (M : ℝ) + 1 ≤ t := by exact_mod_cast ht
    have a1 : ee / t ≤ ee / (M + 1) := div_le_div_of_nonneg_left ee0 (by linarith) ht1
    have hO : (0 : ℝ) < (ONE : ℕ) := by exact_mod_cast (by decide : 0 < ONE)
    have hv' : (u : ℝ) ≤ (ONE : ℕ) * ((coverSum 6 420 tableWeight d M : ℚ) : ℝ) := by exact_mod_cast hv
    have hn' : ((ONE : ℕ) : ℝ) * (352800000000 * M * M * (M + 1) + (2 * M * e1 + e2) * (2 * M + 1)) ≤
        u * (352800000000 * M * M * (M + 1)) := by exact_mod_cast hn
    have hq : (0 : ℝ) < 352800000000 * M * M * (M + 1) := by clear * - hMp; positivity
    have c : 1 + ee / M + ee / (M + 1) ≤ ((coverSum 6 420 tableWeight d M : ℚ) : ℝ) := by
      have h4 := hn'.trans (mul_le_mul_of_nonneg_right hv' hq.le)
      have h5 : 352800000000 * (M : ℝ) * M * (M + 1) + (2 * M * e1 + e2) * (2 * M + 1) ≤
          ((coverSum 6 420 tableWeight d M : ℚ) : ℝ) * (352800000000 * M * M * (M + 1)) :=
        le_of_mul_le_mul_left (by linarith) hO
      have h6 : 1 + ee / M + ee / (M + 1) =
          (352800000000 * M * M * (M + 1) + (2 * M * e1 + e2) * (2 * M + 1)) / (352800000000 * M * M * (M + 1)) := by
        rw [hee]; push_cast; field_simp; ring
      rw [h6, div_le_iff₀ hq]
      exact h5
    have : (1 : ℝ) ≤ ((coverSum 6 420 tableWeight d t : ℚ) : ℝ) := by linarith
    exact_mod_cast this
  · exact h2.use t h6 (by omega)

end ExactScan
end

section -- DivisorScan7Link1
-- Link file 1 of the exact scan for the divisor 7.

namespace ExactScan

-- Link 1 of the exact scan for the divisor 7.
def divisor7Link1 : CoverRun 7 8 1124575743892783852 := (CoverRun.start 7).go 8
-- Link 2 of the exact scan for the divisor 7.
def divisor7Link2 : CoverRun 7 16 1124512976717653496 := divisor7Link1.go 8

end ExactScan
end

section -- DivisorScan7Link2
-- Link file 2 of the exact scan for the divisor 7.

namespace ExactScan

-- Link 3 of the exact scan for the divisor 7.
def divisor7Link3 : CoverRun 7 24 1123683416156601057 := divisor7Link2.go 8

end ExactScan
end

section -- DivisorScan7
-- The lower bound 1 for the weighted sum of the divisor 7.

namespace ExactScan

-- The weighted sum of the divisor 7 is at least 1 from 6 on.
def divisor7 : AtLeastOne 7 := divisor7Link3.finishBound 4

end ExactScan
end

section -- DivisorScan5Link1
-- Link file 1 of the exact scan for the divisor 5.

namespace ExactScan

-- Link 1 of the exact scan for the divisor 5.
def divisor5Link1 : CoverRun 5 8 1122814654040340179 := (CoverRun.start 5).go 8
-- Link 2 of the exact scan for the divisor 5.
def divisor5Link2 : CoverRun 5 16 1123717329323230751 := divisor5Link1.go 8

end ExactScan
end

section -- DivisorScan5Link2
-- Link file 2 of the exact scan for the divisor 5.

namespace ExactScan

-- Link 3 of the exact scan for the divisor 5.
def divisor5Link3 : CoverRun 5 24 1123800326247376381 := divisor5Link2.go 8

end ExactScan
end

section -- DivisorScan5
-- The lower bound 1 for the weighted sum of the divisor 5.

namespace ExactScan

-- The weighted sum of the divisor 5 is at least 1 from 6 on.
def divisor5 : AtLeastOne 5 := divisor5Link3.finishBound 6

end ExactScan
end

section -- DivisorScan3Link1
-- Link file 1 of the exact scan for the divisor 3.

namespace ExactScan

-- Link 1 of the exact scan for the divisor 3.
def divisor3Link1 : CoverRun 3 8 1132608834681994802 := (CoverRun.start 3).go 8
-- Link 2 of the exact scan for the divisor 3.
def divisor3Link2 : CoverRun 3 16 1134155790929342678 := divisor3Link1.go 8

end ExactScan
end

section -- DivisorScan3
-- The lower bound 1 for the weighted sum of the divisor 3.

namespace ExactScan

-- The weighted sum of the divisor 3 is at least 1 from 6 on.
def divisor3 : AtLeastOne 3 := divisor3Link2.finishBound 4

end ExactScan
end

section -- DivisorScan2Link1
-- Link file 1 of the exact scan for the divisor 2.

namespace ExactScan

-- Link 1 of the exact scan for the divisor 2.
def divisor2Link1 : CoverRun 2 8 1216880877116478329 := (CoverRun.start 2).go 8

end ExactScan
end

section -- DivisorScan2
-- The lower bound 1 for the weighted sum of the divisor 2.

namespace ExactScan

-- The weighted sum of the divisor 2 is at least 1 from 6 on.
def divisor2 : AtLeastOne 2 := divisor2Link1.finishBound 1

end ExactScan
end

section -- DivisorScan21Link1
-- Link file 1 of the exact scan for the divisor 21.

namespace ExactScan

-- Link 1 of the exact scan for the divisor 21.
def divisor21Link1 : CoverRun 21 8 1140196515139347045 := (CoverRun.start 21).go 8

end ExactScan
end

section -- DivisorScan21
-- The lower bound 1 for the weighted sum of the divisor 21.

namespace ExactScan

-- The weighted sum of the divisor 21 is at least 1 from 6 on.
def divisor21 : AtLeastOne 21 := divisor21Link1.finishBound 2

end ExactScan
end

section -- DivisorScan15
-- The lower bound 1 for the weighted sum of the divisor 15.

namespace ExactScan

-- The weighted sum of the divisor 15 is at least 1 from 6 on.
def divisor15 : AtLeastOne 15 := (CoverRun.start 15).finishBound 8

end ExactScan
end

section -- DivisorScan35
-- The lower bound 1 for the weighted sum of the divisor 35.

namespace ExactScan

-- The weighted sum of the divisor 35 is at least 1 from 6 on.
def divisor35 : AtLeastOne 35 := (CoverRun.start 35).finishBound 8

end ExactScan
end

section -- DivisorScan105
-- The lower bound 1 for the weighted sum of the divisor 105.

namespace ExactScan

-- The weighted sum of the divisor 105 is at least 1 from 6 on.
def divisor105 : AtLeastOne 105 := (CoverRun.start 105).finishBound 4

end ExactScan
end

section -- DivisorScan30
-- The lower bound 1 for the weighted sum of the divisor 30.

namespace ExactScan

-- The weighted sum of the divisor 30 is at least 1 from 6 on.
def divisor30 : AtLeastOne 30 := (CoverRun.start 30).finishBound 2

end ExactScan
end

section -- DivisorScan10
-- The lower bound 1 for the weighted sum of the divisor 10.

namespace ExactScan

-- The weighted sum of the divisor 10 is at least 1 from 6 on.
def divisor10 : AtLeastOne 10 := (CoverRun.start 10).finishBound 4

end ExactScan
end

section -- DivisorScan6
-- The lower bound 1 for the weighted sum of the divisor 6.

namespace ExactScan

-- The weighted sum of the divisor 6 is at least 1 from 6 on.
def divisor6 : AtLeastOne 6 := (CoverRun.start 6).finishBound 4

end ExactScan
end

section -- DivisorScan4
-- The lower bound 1 for the weighted sum of the divisor 4.

namespace ExactScan

-- The weighted sum of the divisor 4 is at least 1 from 6 on.
def divisor4 : AtLeastOne 4 := (CoverRun.start 4).finishBound 4

end ExactScan
end

section -- DivisorScan14
-- The lower bound 1 for the weighted sum of the divisor 14.

namespace ExactScan

-- The weighted sum of the divisor 14 is at least 1 from 6 on.
def divisor14 : AtLeastOne 14 := (CoverRun.start 14).finishBound 3

end ExactScan
end

section -- DivisorScan12
-- The lower bound 1 for the weighted sum of the divisor 12.

namespace ExactScan

-- The weighted sum of the divisor 12 is at least 1 from 6 on.
def divisor12 : AtLeastOne 12 := (CoverRun.start 12).finishBound 3

end ExactScan
end

section -- DivisorScan28
-- The lower bound 1 for the weighted sum of the divisor 28.

namespace ExactScan

-- The weighted sum of the divisor 28 is at least 1 from 6 on.
def divisor28 : AtLeastOne 28 := (CoverRun.start 28).finishBound 2

end ExactScan
end

section -- DivisorScan70
-- The lower bound 1 for the weighted sum of the divisor 70.

namespace ExactScan

-- The weighted sum of the divisor 70 is at least 1 from 6 on.
def divisor70 : AtLeastOne 70 := (CoverRun.start 70).finishBound 2

end ExactScan
end

section -- DivisorScan42
-- The lower bound 1 for the weighted sum of the divisor 42.

namespace ExactScan

-- The weighted sum of the divisor 42 is at least 1 from 6 on.
def divisor42 : AtLeastOne 42 := (CoverRun.start 42).finishBound 2

end ExactScan
end

section -- DivisorScan20
-- The lower bound 1 for the weighted sum of the divisor 20.

namespace ExactScan

-- The weighted sum of the divisor 20 is at least 1 from 6 on.
def divisor20 : AtLeastOne 20 := (CoverRun.start 20).finishBound 2

end ExactScan
end

section -- DivisorScan210
-- The lower bound 1 for the weighted sum of the divisor 210.

namespace ExactScan

-- The weighted sum of the divisor 210 is at least 1 from 6 on.
def divisor210 : AtLeastOne 210 := (CoverRun.start 210).finishBound 2

end ExactScan
end

section -- DivisorScan140
-- The lower bound 1 for the weighted sum of the divisor 140.

namespace ExactScan

-- The weighted sum of the divisor 140 is at least 1 from 6 on.
def divisor140 : AtLeastOne 140 := (CoverRun.start 140).finishBound 1

end ExactScan
end

section -- DivisorScan84
-- The lower bound 1 for the weighted sum of the divisor 84.

namespace ExactScan

-- The weighted sum of the divisor 84 is at least 1 from 6 on.
def divisor84 : AtLeastOne 84 := (CoverRun.start 84).finishBound 1

end ExactScan
end

section -- DivisorScan420
-- The lower bound 1 for the weighted sum of the divisor 420.

namespace ExactScan

-- The weighted sum of the divisor 420 is at least 1 from 6 on.
def divisor420 : AtLeastOne 420 := (CoverRun.start 420).finishBound 1

end ExactScan
end

section -- DivisorScan60
-- The lower bound 1 for the weighted sum of the divisor 60.

namespace ExactScan

-- The weighted sum of the divisor 60 is at least 1 from 6 on.
def divisor60 : AtLeastOne 60 := (CoverRun.start 60).finishBound 1

end ExactScan
end

section -- DivisorScanAll
-- All divisors of 420 other than 1 are covered.


namespace ExactScan


-- For every divisor of 420 other than 1 the weighted sum is at least 1 from 6 on.
/-- `F_d ≥ 1` for all `d ∣ 420`, `d ≠ 1` -/
theorem divisors_covered (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) : AtLeastOne d := by
  have h := mem_divs d hd
  simp only [tableDivisors, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact absurd rfl hd1
  exact divisor2
  exact divisor3
  exact divisor4
  exact divisor5
  exact divisor6
  exact divisor7
  exact divisor10
  exact divisor12
  exact divisor14
  exact divisor15
  exact divisor20
  exact divisor21
  exact divisor28
  exact divisor30
  exact divisor35
  exact divisor42
  exact divisor60
  exact divisor70
  exact divisor84
  exact divisor105
  exact divisor140
  exact divisor210
  exact divisor420

end ExactScan

/-
Measured, 6 GiB VM, 2 cores, one compile at a time. s = seconds, M = peak MiB.
All 23 divisors `d > 1` of 420 hold.

`DivisorScanFinish` computes the two error sums with forced `Nat` passes (`error_sums`).  With the sums on `Int`
the checks compiled (divisor2 39 s 5612 M, divisor5 129 s 5548 M), but on divisor2 con-ron was killed, out of
memory (106 s, 5777 M); nanoda 129 s 3575 M, leanchecker 145 s 4898 M, lean4lean 91 s 4058 M.

Compile (`parts.py check`, imports already compiled):
  DivisorScanFinish 3 s 3112 M
  DivisorScan2Link1 4 s 3659 M
  DivisorScan2 4 s 3080 M
  DivisorScan3Link1 12 s 4213 M
  DivisorScan3 8 s 3442 M
  DivisorScan4 7 s 3375 M
  DivisorScan5Link1 11 s 4217 M
  DivisorScan5Link2 7 s 3689 M
  DivisorScan5 12 s 3687 M
  DivisorScan6 9 s 3415 M
  DivisorScan7Link1 12 s 4217 M
  DivisorScan7Link2 7 s 3690 M
  DivisorScan7 8 s 3472 M
  DivisorScan10 9 s 3429 M
  DivisorScan12 6 s 3244 M
  DivisorScan14 8 s 3312 M
  DivisorScan15 10 s 3890 M
  DivisorScan20 6 s 3147 M
  DivisorScan21Link1 5 s 3661 M
  DivisorScan21 7 s 3221 M
  DivisorScan28 6 s 3133 M
  DivisorScan30 7 s 3189 M
  DivisorScan35 10 s 3922 M
  DivisorScan42 6 s 3197 M
  DivisorScan60 4 s 2995 M
  DivisorScan70 5 s 3208 M
  DivisorScan84 5 s 2999 M
  DivisorScan105 6 s 3400 M
  DivisorScan140 5 s 3000 M
  DivisorScan210 6 s 3172 M
  DivisorScan420 5 s 2998 M
  DivisorScanAll 2 s 2712 M

Kernels (`kernels.sh`, all four said yes each time):
  theorem                     con-ron       nanoda        leanchecker   lean4lean
  ExactScan.divisor2                   47 s 1824 M   25 s  838 M   40 s 1234 M   44 s 1120 M
  ExactScan.divisor3                   63 s 2424 M   42 s  980 M   58 s 1287 M   52 s 1603 M
  ExactScan.divisor420                 46 s 1498 M   23 s  517 M   40 s  723 M   41 s  804 M
  ExactScan.divisors_covered (all d)       314 s 2847 M  247 s 1128 M  245 s 1562 M  294 s 1811 M

Not only memory limits a kernel: con-ron also limits the definitions that one check unfolds in its
comparison of terms (`fuel exhausted: defeq loop`). With `force` in every round of the 420-round loops
divisor2 failed so; with one unfolding per round (`again`) it passes. With none, the compiler's own kernel recurses too deep.
A longer loop inside one theorem has to be measured with con-ron.
-/
end

section -- PrimeSmallLemmas
-- Small definitions and lemmas that the proofs of the prime facts share: constants, premises and bounds of exp.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The lines are taken from that file; lemma is written as theorem and comments are added.

noncomputable section
open Real Chebyshev
namespace H2Proof

/-- The lower factor for psi from e to the 20 on, a little below .9897768. -/
def LT : ℝ := 158348247/160000000

/-- The upper factor for psi from e to the 20 on, a little above 1.0105628. -/
def UT : ℝ := 161706601/160000000

/-- The premise on psi for large numbers: 1.12 x from 0 on, and between LT x and UT x from e to the 20 on. -/
def PsiBounds : Prop :=
  (∀ x:ℝ,0 ≤ x → psi x ≤ 112/100*x) ∧
  (∀ x:ℝ,exp 20 ≤ x → LT*x ≤ psi x ∧ psi x ≤ UT*x)

/-- A numeric lower bound for e to the 10, used to absorb error terms. -/
theorem exp_10_low : 21900 ≤ exp 10 := by
  rw [show (10:ℝ) = (10:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10)

/-- A numeric lower bound for e to the 20, the level from which the sharp bounds are used. -/
theorem exp_20_low : 480000000 ≤ exp 20 := by
  rw [show (20:ℝ) = (20:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 20)

/-- The exponential of any number at least k is at least 2.718 to the k. -/
theorem exp_lower_nat (k:ℕ) {z:ℝ} (h : (k:ℝ) ≤ z) : (2.718:ℝ)^k ≤ exp z := by
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) k).trans
  rw [← exp_nat_mul,mul_one]
  exact exp_le_exp.mpr h

/-- The exponential of a whole number k is at most 2.719 to the k. -/
theorem exp_upper_nat (k:ℕ) : exp (k:ℝ) ≤ (2.719:ℝ)^k := by
  simpa only [← exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.719) k

/-- The premise on psi that needs no large numbers: at most 1.12 x from 0 on, at least .9 x from 3333 on. -/
def ChebGlobal : Prop := (∀ x:ℝ,0 ≤ x → psi x ≤ 112/100*x) ∧
  (∀ x:ℝ,3333 ≤ x → 90/100*x ≤ psi x)

end H2Proof
end
end

section -- PsiStirling
-- The logarithm of the factorial of the floor: its expansion over von Mangoldt weights and its Stirling bounds.
-- The proofs of the psi bounds and of the prime product bounds use them to turn sums of logarithms into psi.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The definition and statements follow that file; the proofs are shortened with lemmas of Mathlib.

noncomputable section
open Real Finset
open ArithmeticFunction (vonMangoldt)
namespace H2Proof

/-- The sum of log m over 1 <= m <= x, written as the logarithm of a factorial. -/
def logFactFn (x:ℝ) : ℝ := log (Nat.factorial ⌊x⌋₊)

/-- The factorial sum at y/d is the von Mangoldt sum up to y with weights floor(y)/n/d.
It lets sums at several divided points be combined term by term. -/
theorem logFactFn_div_eq_sum (y:ℝ) (d:ℕ) :
    logFactFn (y/d) = ∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n*((⌊y⌋₊/n/d:ℕ):ℝ) := by
  have h (N:ℕ) : log (Nat.factorial N) = ∑ n ∈ Ioc 0 N, vonMangoldt n*((N/n:ℕ):ℝ) := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum,ArithmeticFunction.vonMangoldt_mul_zeta]
    induction N with
    | zero => simp
    | succ k ih =>
      rw [sum_Ioc_succ_top k.zero_le,← ih,Nat.factorial_succ,Nat.cast_mul,
        log_mul (by positivity) (by positivity),add_comm]
      rfl
  rw [logFactFn,Nat.floor_div_natCast,h,
    ← sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self ⌊y⌋₊ d)) (fun n hn hnot => by
      have : ⌊y⌋₊/d < n := by simp only [mem_Ioc] at hn hnot; omega
      rw [Nat.div_right_comm,Nat.div_eq_of_lt this,Nat.cast_zero,mul_zero])]
  exact sum_congr rfl fun n _ => by rw [Nat.div_right_comm]

/-- Stirling bounds: the factorial sum at t differs from t log t - t by about half of log z, for any z >= max(1, t). -/
theorem stirling_bounds {t z:ℝ} (ht : 0 < t) (htz : t ≤ z) (hz : 1 ≤ z) :
    -(log z)/2 ≤ logFactFn t-(t*log t-t) ∧ logFactFn t-(t*log t-t) ≤ log z/2+1 := by
  have hz0 := log_nonneg hz
  unfold logFactFn
  rcases lt_or_ge t 1 with h|h
  · rw [Nat.floor_eq_zero.mpr h,Nat.factorial_zero,Nat.cast_one,log_one]
    have h1 := mul_nonpos_of_nonneg_of_nonpos ht.le (log_nonpos ht.le h.le)
    have h2 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) ht.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ ht.ne'] at h2
    constructor <;> linarith
  have hN : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast h)
  have hNt := Nat.floor_le ht.le
  have htN := Nat.lt_floor_add_one t
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' hN
  have low := Stirling.le_log_factorial_stirling (n := ⌊t⌋₊) (by omega)
  have up : log (Stirling.stirlingSeq ⌊t⌋₊) ≤ log (Stirling.stirlingSeq 1) := by
    rw [hk]
    exact log_le_log (Stirling.stirlingSeq'_pos k) (Stirling.stirlingSeq'_antitone (Nat.zero_le k))
  generalize ⌊t⌋₊ = N at *
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  rw [Stirling.log_stirlingSeq_formula,Stirling.stirlingSeq_one,log_mul two_ne_zero hN0.ne',
    log_div hN0.ne' (exp_ne_zero 1),log_div (exp_ne_zero 1) (by positivity),log_sqrt zero_le_two,
    log_exp] at up
  have hlt := log_nonneg h
  have hltz := log_le_log ht htz
  have a := log_le_sub_one_of_pos (div_pos ht hN0)
  have b := log_le_sub_one_of_pos (div_pos hN0 ht)
  rw [log_div ht.ne' hN0.ne'] at a
  rw [log_div hN0.ne' ht.ne'] at b
  have a' := mul_le_mul_of_nonneg_left a hN0.le
  have b' := mul_le_mul_of_nonneg_left b ht.le
  rw [mul_sub (N:ℝ) (t/N),mul_div_cancel₀ t hN0.ne'] at a'
  rw [mul_sub t (N/t),mul_div_cancel₀ (N:ℝ) ht.ne'] at b'
  have c := mul_le_mul_of_nonneg_right (by linarith : t-N ≤ 1) hlt
  have d := mul_nonneg (sub_nonneg.mpr hNt) (log_nonneg hN1)
  have e : log t-log N ≤ log (2*π) := by
    rw [← log_div ht.ne' hN0.ne']
    refine log_le_log (div_pos ht hN0) ((div_le_iff₀ hN0).mpr ?_)
    nlinarith [two_le_pi]
  have f := log_le_log hN0 hNt
  constructor <;> linarith

end H2Proof
end
end

section -- PsiSimpleBounds
-- The simple bounds of psi: at most 1.12 x from 0 on, and at least .9 x from 3333 on.
-- They serve where no error term may stand, and as premises of the sharp bounds and of the prime product bounds.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The method and statements follow that file; the proofs are shortened with lemmas of Mathlib.

noncomputable section
open Real Finset Chebyshev
open ArithmeticFunction (vonMangoldt)
namespace H2Proof

/-- The least common multiple of 1 to n, computed step by step for the kernel. -/
def lcmRec : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (i+1) (lcmRec i)

/-- Checks for every i up to n that the lcm of 1 to i is at most 2 to the 8i/5. -/
def lcmTest : ℕ → Bool
  | 0 => true
  | i+1 => lcmTest i && decide (lcmRec (i+1) ≤ 2^((i+1)*8/5))

/-- The check holds up to 2000. This is the computed start of the upper bound of psi. -/
def lcm_test_2000 : lcmTest 2000 = true := by decide +kernel

/-- The upper bound of psi for x below 2001, from the computed check. -/
theorem psi_small {x:ℝ} (hx : 0 ≤ x) (hu : ⌊x⌋₊ ≤ 2000) : psi x ≤ 112/100*x := by
  have sound (m:ℕ) (h : lcmTest m = true) (n:ℕ) (hn : n ≤ m) : lcmRec n ≤ 2^(n*8/5) := by
    induction m with
    | zero =>
      obtain rfl : n = 0 := by omega
      decide
    | succ m ih =>
      rw [lcmTest,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases hn.eq_or_lt with rfl|h1
      · exact h.2
      · exact ih h.1 (by omega)
  have eq (n:ℕ) : lcmRec n = Nat.lcmUpto n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [lcmRec,ih,Nat.lcmUpto,Nat.lcmUpto,← insert_Icc_right_eq_Icc_add_one (by omega),lcm_insert]
      rfl
  have h := sound _ lcm_test_2000 _ hu
  rw [eq] at h
  have hm : (Nat.lcmUpto ⌊x⌋₊:ℝ) ≤ (2:ℝ)^(⌊x⌋₊*8/5) := by exact_mod_cast h
  have ha := log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) hm
  rw [log_pow] at ha
  have hb : ((⌊x⌋₊*8/5:ℕ):ℝ)*5 ≤ (⌊x⌋₊:ℝ)*8 := by exact_mod_cast Nat.div_mul_le_self _ 5
  rw [psi_eq_psi_coe_floor,psi_eq_log_lcmUpto]
  linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (⌊x⌋₊*8/5)),
    Nat.floor_le hx]

/-- Chebyshev's step with the period 30 weights: psi y - psi (y/6) and psi y against .92 y.
It gives both simple bounds and a start of the prime product bounds. -/
theorem psi_step {y:ℝ} (hy : 1 ≤ y) :
    psi y-psi (y/6) ≤ 0.9214*y+2.5*log y+2 ∧ 0.9212*y-2.5*log y-3 ≤ psi y := by
  have hy0 : 0 < y := by linarith
  let g (m:ℕ) : ℤ := (m:ℤ)-(m/2:ℕ)-(m/3:ℕ)-(m/5:ℕ)+(m/30:ℕ)
  have hg (m:ℕ) : 0 ≤ g m ∧ g m ≤ 1 := by dsimp only [g]; omega
  have hg1 (m:ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) : g m = 1 := by dsimp only [g]; omega
  let U : ℝ := logFactFn (y/(1:ℕ))-logFactFn (y/(2:ℕ))-logFactFn (y/(3:ℕ))-
    logFactFn (y/(5:ℕ))+logFactFn (y/(30:ℕ))
  have hU : U = ∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n*(g (⌊y⌋₊/n):ℝ) := by
    simp only [U,logFactFn_div_eq_sum,← sum_sub_distrib,← sum_add_distrib,g,Nat.div_one]
    exact sum_congr rfl fun n _ => by simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]; ring
  have lower : psi y-psi (y/6) ≤ U := by
    have hsub : Ioc 0 ⌊y/6⌋₊ ⊆ Ioc 0 ⌊y⌋₊ :=
      Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
    rw [hU,psi,psi,← sum_sdiff hsub,add_sub_cancel_right]
    refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun n _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by exact_mod_cast (hg _).1))
    have h6 : ⌊y/6⌋₊ = ⌊y⌋₊/6 := by exact_mod_cast Nat.floor_div_natCast y 6
    rw [h6,mem_sdiff,mem_Ioc,mem_Ioc] at hn
    have h1 : 1 ≤ ⌊y⌋₊/n := (Nat.le_div_iff_mul_le hn.1.1).mpr (by omega)
    have h5 : ⌊y⌋₊/n < 6 := (Nat.div_lt_iff_lt_mul hn.1.1).mpr (by omega)
    rw [hg1 _ h1 (by omega),Int.cast_one,mul_one]
  have upper : U ≤ psi y := by
    rw [hU,psi]
    exact sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (by exact_mod_cast (hg _).2)
  have err (d:ℕ) (hd : 1 ≤ d) := stirling_bounds (t := y/d) (z := y)
    (div_pos hy0 (Nat.cast_pos.mpr hd)) (div_le_self hy0.le (Nat.one_le_cast.mpr hd)) hy
  have h1 := err 1 le_rfl
  have h2 := err 2 (by norm_num)
  have h3 := err 3 (by norm_num)
  have h5 := err 5 (by norm_num)
  have h30 := err 30 (by norm_num)
  have main (d:ℕ) (hd : 1 ≤ d) : y/d*log (y/d)-y/d = (log y-log d-1)/d*y := by
    rw [log_div hy0.ne' (Nat.cast_ne_zero.mpr (by omega))]; ring
  rw [main 1 le_rfl] at h1
  rw [main 2 (by norm_num)] at h2
  rw [main 3 (by norm_num)] at h3
  rw [main 5 (by norm_num)] at h5
  rw [main 30 (by norm_num),show ((30:ℕ):ℝ) = 2*3*5 by norm_num,
    log_mul (by norm_num) (by norm_num),log_mul two_ne_zero three_ne_zero] at h30
  norm_num only [Nat.cast_ofNat,Nat.cast_one,log_one] at h1 h2 h3 h5 h30
  have c1 : 0.9212 ≤ log 2/2+log 3/3+log 5/5-(log 2+log 3+log 5)/30 := by
    linarith [log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]
  have c2 : log 2/2+log 3/3+log 5/5-(log 2+log 3+log 5)/30 ≤ 0.9214 := by
    linarith [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]
  have d1 := mul_le_mul_of_nonneg_right c1 hy0.le
  have d2 := mul_le_mul_of_nonneg_right c2 hy0.le
  simp only [U,Nat.cast_ofNat,Nat.cast_one] at lower upper
  constructor <;> linarith

/-- For x from 2000 on, log x is at most 7 + x/2000. -/
theorem cheap_log {x:ℝ} (hx : 2000 ≤ x) : log x ≤ 7+x/2000 := by
  have hl : log 2000 ≤ 8 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (exp_lower_nat 8 (by norm_num))
  have he := log_le_sub_one_of_pos (by positivity : 0 < x/2000)
  rw [log_div (by positivity) (by norm_num)] at he
  linarith

/-- F2, upper side: psi x is at most 1.12 x for every x from 0 on. -/
theorem psi_all (x:ℝ) (hx : 0 ≤ x) : psi x ≤ 112/100*x := by
  induction h : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : n ≤ 2000
    · exact psi_small hx (h.trans_le he)
    have h0 : 2000 ≤ x := le_trans (by exact_mod_cast (by omega : 2000 ≤ ⌊x⌋₊)) (Nat.floor_le hx)
    have hlt : ⌊x/6⌋₊ < n := by
      apply (Nat.floor_lt (by positivity)).mpr
      have h1 := Nat.lt_floor_add_one x
      rw [h] at h1
      linarith
    have hrec := ih _ hlt (x/6) (by positivity) rfl
    linarith [(psi_step (y:=x) (by linarith)).1,cheap_log h0]

/-- F2, both sides: psi x is at most 1.12 x from 0 on and at least .9 x from 3333 on. -/
theorem global_cheb : ChebGlobal :=
  ⟨psi_all,fun x hx => by
    linarith [(psi_step (y:=x) (by linarith)).2,cheap_log (x:=x) (by linarith)]⟩

end H2Proof
end
end

section -- PsiCheckProgram
-- The check program of the sharp psi bounds and its soundness (`check_sound`): it tests two inequalities on
-- counts of multiples for up to thousands of numbers at once, each number in its own 64 bits of one long number.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.

open Finset
namespace PsiCheck

-- Lane encoding, pulse trains and masked comparison adapted from @longvvy,
-- Erdos542.erdos_542.variants.only_two.R3.H1. The DE application below
-- works with two lists of signed periods and sparse jumps.

def B : ℕ := 2^64
theorem bp : 1 < B := by decide

def enc (n:ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n,f i*B^(n-1-i)

theorem enc_succ (n:ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = enc n f*B+f n := by
  unfold enc
  rw [sum_range_succ,sum_mul]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc,← pow_succ,show n-1-i+1=n-i by have := mem_range.mp hi; omega]

theorem enc_add (m n:ℕ) (f : ℕ → ℕ) :
    enc (m+n) f = enc m f*B^n+enc n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [← Nat.add_assoc,enc_succ,ih,enc_succ,pow_succ]
    ring

theorem enc_lt {n:ℕ} {f : ℕ → ℕ} (h : ∀ i < n,f i < B) :
    enc n f < B^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ,pow_succ]
    have := Nat.mul_le_mul_right B (ih fun i hi => h i (by omega))
    rw [Nat.succ_mul] at this
    have := h n (by omega)
    omega

theorem enc_eq {n:ℕ} {f g : ℕ → ℕ} (h : ∀ i < n,f i = g i) :
    enc n f = enc n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem enc_zero {n:ℕ} {f : ℕ → ℕ} (h : ∀ i < n,f i = 0) :
    enc n f = 0 :=
  sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi),zero_mul]

/-- Adds to `x` its shifts by p, 2p, 4p, ...: after `i` steps the pattern `x` stands `2^i` times, `p` bits apart. -/
def ramp (p:ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    fun i f x => let y := f x; y+(y <<< (p <<< i))

def train (p r c i:ℕ) : ℕ := if i % p = r then c else 0

theorem shiftB (x n:ℕ) : x <<< (64*n) = x*B^n := by
  rw [Nat.shiftLeft_eq,pow_mul]; rfl

theorem ramp_eq {p r c:ℕ} (hr : r < p) (k:ℕ) :
    ramp (64*p) k (c <<< (64*(p-1-r))) = enc (p*2^k) (train p r c) := by
  induction k with
  | zero =>
    change c <<< _ = _
    rw [shiftB,pow_zero,mul_one,enc,sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [train,Nat.mod_eq_of_lt hr]
    intro i hi ne
    simp [train,Nat.mod_eq_of_lt (mem_range.mp hi),ne]
  | succ k ih =>
    simp only [ramp] at ih ⊢
    rw [ih,Nat.shiftLeft_eq (64*p),Nat.mul_assoc,shiftB,pow_succ,Nat.mul_two,Nat.mul_add,
      enc_add,Nat.add_comm]
    congr 1
    apply enc_eq
    intro i _
    simp [train,Nat.add_mod]

def pulse (l h p b c:ℕ) :=
  if c == 0 then 0 else
  let r := (b+p-1-l%p)%p
  let k := Nat.log2 (h/p)+1
  ramp (64*p) k (c <<< (64*(p-1-r))) >>> (64*(p*2^k-h))

theorem pulse_eq (l h p b c:ℕ) (hp : 0 < p) (hb : 1 ≤ b) (hc : c < B) :
    pulse l h p b c = enc h (fun i => if (l+i+1)%p = b%p then c else 0) := by
  unfold pulse
  split
  · rename_i e
    simp [beq_iff_eq.mp e,enc]
  let r := (b+p-1-l%p)%p
  let k := Nat.log2 (h/p)+1
  have hr : r < p := Nat.mod_lt _ hp
  have len : h ≤ p*2^k := by
    rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_log2_self))
  dsimp only
  rw [ramp_eq hr,Nat.shiftRight_eq_div_pow,pow_mul]
  change enc (p*2^k) _/B^(p*2^k-h) = _
  conv => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le len]
  rw [enc_add,Nat.mul_comm (enc h _),Nat.mul_add_div (by have := bp; positivity),Nat.div_eq_of_lt,add_zero]
  · apply enc_eq
    intro i _
    have he : (l+i+1)%p = b%p ↔ i%p = r := by
      have h₁ := Nat.mod_lt l hp
      have e : l%p+1+(b+p-1-l%p) = b+p := by omega
      rw [show (l+i+1)%p = (l%p+1+i)%p by
        rw [show l+i+1=l+1+i by omega,Nat.add_mod (l+1),Nat.add_mod (l%p+1),Nat.mod_add_mod l p 1]]
      unfold r
      change Nat.ModEq p _ _ ↔ Nat.ModEq p _ _
      constructor
      · intro z
        apply Nat.ModEq.add_left_cancel' (l%p+1)
        rw [e]
        exact z.trans (by simp [Nat.ModEq])
      · intro z
        exact (z.add_left (l%p+1)).trans (by rw [e]; simp [Nat.ModEq])
    simp [train,he]
  · apply enc_lt
    intro i _
    unfold train
    split <;> have := bp <;> omega

def pref (f : ℕ → ℕ) (i:ℕ) := ∑ j ∈ range (i+1),f j

theorem enc_pref (n:ℕ) (f : ℕ → ℕ) (h : ∑ j ∈ range n,f j < B-1) :
    enc n f*B/(B-1) = enc n (pref f) := by
  have eq : enc n f*B = (B-1)*enc n (pref f) + ∑ j ∈ range n,f j := by
    clear h
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ,enc_succ,add_mul,ih,pref,sum_range_succ]
      have e : B = B-1+1 := by have := bp; omega
      generalize B-1 = c at *
      rw [e]; ring
  rw [eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,add_zero]

def M : ℕ := 2^63
def ones (h:ℕ) := ((1 <<< (64*h))-1)/(B-1)

theorem enc_const (n c:ℕ) : enc n (fun _ => c) = c*ones n := by
  have e : B^n = (B-1)*enc n (fun _ => 1)+1 := by
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ,pow_succ,ih]
      have eq : B = B-1+1 := by have := bp; omega
      generalize B-1 = k at *
      rw [eq]; ring
  rw [ones,shiftB,one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by have := bp; omega)]
  simp [enc,mul_sum]

theorem top_bit (n:ℕ) (f : ℕ → ℕ) (hf : ∀ i < n,f i < B) (i:ℕ) (hi : i < n) :
    (enc n f).testBit (63+64*(n-1-i)) = (f i).testBit 63 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [enc_succ,Nat.add_sub_cancel]
    have e := hf n (by omega)
    by_cases h : i = n
    · subst i
      have he : (enc n f*B+f n) % 2^64 = f n := by
        change _ % B = _
        rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e]
      have H := congrArg (fun x : ℕ => x.testBit 63) he
      rw [Nat.testBit_mod_two_pow] at H
      simpa using H
    · rw [show 63+64*(n-i) = 63+64*(n-1-i)+64 by omega,← Nat.testBit_div_two_pow]
      change ((_+_)/B).testBit _ = _
      rw [Nat.mul_comm,Nat.mul_add_div (by decide : 0 < B),Nat.div_eq_of_lt e,add_zero]
      exact ih (fun j hj => hf j (by omega)) (by omega)

def maskCheck (n c x y:ℕ) :=
  let mask := M*ones n
  ((mask+c*ones n+y-x) &&& mask) == mask

theorem mask_spec {n c:ℕ} {f g : ℕ → ℕ} (hc : c ≤ M/2)
    (hf : ∀ i < n,f i < M/2) (hg : ∀ i < n,g i < M/2)
    (ok : maskCheck n c (enc n f) (enc n g) = true) :
    ∀ i < n,f i ≤ c+g i := by
  let z (i:ℕ) := M+c+g i-f i
  have eq : M*ones n+c*ones n+enc n g-enc n f = enc n z := by
    apply Nat.sub_eq_of_eq_add
    rw [← enc_const,← enc_const]
    simp only [enc,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hf i (mem_range.mp hi)
    rw [← add_mul,← add_mul,← add_mul]
    congr 1
    unfold z
    omega
  intro i hi
  unfold maskCheck at ok
  dsimp only at ok
  rw [beq_iff_eq,eq,← enc_const] at ok
  have bit := congrArg (fun x : ℕ => x.testBit (63+64*(n-1-i))) ok
  have hz : ∀ j < n,z j < B := by
    intro j hj
    have := hg j hj
    unfold z
    unfold M B at *
    omega
  rw [Nat.testBit_and,top_bit n z hz i hi,
    top_bit n (fun _ => M) (by intros; decide) i hi] at bit
  have mb : M.testBit 63 = true := by decide
  rw [mb,Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at bit
  by_contra! h
  have he : z i < 2^63 := by unfold z M; omega
  rw [Nat.div_eq_of_lt he] at bit
  contradiction

def rows (l h:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => pulse l h (d+1) (d+1) 1+rows l h ds

def ticks (t:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (if t % (d+1) = 0 then 1 else 0)+ticks t ds

/-- The sum over `d` in the list of the number of multiples of `d + 1` up to `t`. -/
def counts (t:ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => t/(d+1)+counts t ds

def tracks (l h:ℕ) (ds : List ℕ) :=
  counts l ds*ones h+rows l h ds*B/(B-1)

theorem enc_plus (n:ℕ) (f g : ℕ → ℕ) :
    enc n f+enc n g = enc n (fun i => f i+g i) := by
  simp only [enc,add_mul,sum_add_distrib]

theorem enc_scale (n c:ℕ) (f : ℕ → ℕ) :
    c*enc n f = enc n (fun i => c*f i) := by
  simp only [enc,mul_sum,mul_assoc]

theorem rows_eq (l h:ℕ) (ds : List ℕ) :
    rows l h ds = enc h (fun i => ticks (l+i+1) ds) := by
  induction ds with
  | nil => simp [rows,ticks,enc]
  | cons d ds ih =>
    rw [rows,ih,pulse_eq _ _ _ _ _ (by omega) (by omega) bp,Nat.mod_self,enc_plus]
    rfl

theorem counts_next (l:ℕ) (ds : List ℕ) :
    counts (l+1) ds = counts l ds+ticks (l+1) ds := by
  induction ds with
  | nil => simp [counts,ticks]
  | cons d ds ih =>
    rw [counts,counts,ticks,ih]
    have h : (l+1)/(d+1) = l/(d+1)+(if (l+1)%(d+1) = 0 then 1 else 0) := by
      rw [Nat.succ_div]
      simp only [Nat.dvd_iff_mod_eq_zero]
    rw [h]; omega

theorem counts_sum (l h:ℕ) (ds : List ℕ) :
    counts (l+h) ds = counts l ds + ∑ j ∈ range h,ticks (l+j+1) ds := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,counts_next,ih,sum_range_succ,Nat.add_assoc]

theorem counts_bound (t:ℕ) (ds : List ℕ) : counts t ds ≤ ds.length*t := by
  induction ds with
  | nil => simp [counts]
  | cons d ds ih =>
    rw [counts,List.length_cons,Nat.succ_mul]
    have := Nat.div_le_self t (d+1)
    omega

theorem tracks_eq {l h:ℕ} (hl : l+h ≤ 400000) {ds : List ℕ} (hd : ds.length ≤ 2048) :
    tracks l h ds = enc h (fun i => counts (l+i+1) ds) := by
  have hh : ∑ j ∈ range h,ticks (l+j+1) ds < B-1 := by
    have hb := (counts_bound (l+h) ds).trans (Nat.mul_le_mul hd hl)
    rw [counts_sum] at hb
    unfold B
    omega
  rw [tracks,rows_eq,enc_pref _ _ hh,← enc_const,enc_plus]
  apply enc_eq
  intro i _
  exact (counts_sum l (i+1) ds).symm

/-- The sum of the weights of the corrections that start at a number up to `t`. -/
def jumps (t:ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,c)::ws => (if m ≤ t then c else 0)+jumps t ws

def packedJumps (l h:ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,c)::ws => c*ones (min h (l+h+1-m))+packedJumps l h ws

theorem enc_jump (l h m c:ℕ) : c*ones (min h (l+h+1-m)) =
    enc h (fun i => if m ≤ l+i+1 then c else 0) := by
  let a := h-min h (l+h+1-m)
  let b := min h (l+h+1-m)
  have ha : a+b=h := by unfold a b; omega
  rw [← enc_const]
  conv_rhs => arg 1; rw [← ha]
  rw [enc_add,enc_zero (n:=a) (f:=fun i => if m ≤ l+i+1 then c else 0) (by
    intro i hi
    exact if_neg (by unfold a at hi; omega)),zero_mul,zero_add]
  apply enc_eq
  intro i hi
  exact (if_pos (by unfold a b at *; omega)).symm

theorem packed_eq (l h:ℕ) (ws : List (ℕ × ℕ)) :
    packedJumps l h ws = enc h (fun i => jumps (l+i+1) ws) := by
  induction ws with
  | nil => simp [packedJumps,jumps,enc]
  | cons x ws ih =>
    rcases x with ⟨m,c⟩
    rw [packedJumps,enc_jump,ih,enc_plus]
    rfl

/-- The sum of the corrections only grows. -/
theorem jumps_le (t u:ℕ) (h : t ≤ u) (ws : List (ℕ × ℕ)) : jumps t ws ≤ jumps u ws := by
  induction ws with
  | nil => exact le_rfl
  | cons x ws ih =>
    rcases x with ⟨m,c⟩
    rw [jumps,jumps]
    split_ifs <;> omega

/-- The weight 1 in the fixed-point numbers of the coefficients, 2 to the 30. -/
def weightUnit : ℕ := 1073741824
/-- Coefficients of a combination of Stirling sums: weight 1 on the divisors `d + 1` with `d` in `pos`, -1 on
those in `neg`, a weight between `low` and `high` on `d + 1`, and corrections below (`down`) and above (`up`). -/
structure PsiCoefficientSystem where
  d : ℕ
  low : ℕ
  high : ℕ
  pos : List ℕ
  neg : List ℕ
  down : List (ℕ × ℕ)
  up : List (ℕ × ℕ)

/-- The sizes under which the check program cannot overflow. -/
def systemBounded (a : PsiCoefficientSystem) := a.pos.length ≤ 2048 ∧ a.neg.length ≤ 2048 ∧
  a.low ≤ weightUnit ∧ a.high ≤ weightUnit ∧ jumps 400000 a.down ≤ 1000*weightUnit ∧
  jumps 400000 a.up ≤ 1000*weightUnit

/-- At `t` the combination of the counts of multiples is at least 1 minus the corrections below and at most
1 plus the corrections above, in units of `weightUnit`. -/
def middle (a : PsiCoefficientSystem) (t:ℕ) :=
  weightUnit+weightUnit*counts t a.neg ≤ weightUnit*counts t a.pos+a.low*counts t [a.d]+jumps t a.down ∧
  weightUnit*counts t a.pos+a.high*counts t [a.d] ≤ weightUnit+weightUnit*counts t a.neg+jumps t a.up

/-- The check program: tests `middle` for all `t` from `l + 1` to `l + h` at once. -/
def check (a : PsiCoefficientSystem) (l h:ℕ) :=
  let x := weightUnit*tracks l h a.pos
  let y := weightUnit*ones h+weightUnit*tracks l h a.neg
  let z := tracks l h [a.d]
  maskCheck h 0 y (x+a.low*z+packedJumps l h a.down) &&
  maskCheck h 0 (x+a.high*z) (y+packedJumps l h a.up)

/-- If the check program says yes, then `middle` holds for each `t` from `l + 1` to `l + h`. -/
theorem check_sound {a : PsiCoefficientSystem} (ha : systemBounded a) {l h:ℕ} (hl : l+h ≤ 400000)
    (ok : check a l h = true) {t:ℕ} (ht : l < t) (hu : t ≤ l+h) : middle a t := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ha
  have bounds (i:ℕ) (hi : i < h) :
      weightUnit*counts (l+i+1) a.pos+a.low*counts (l+i+1) [a.d]+jumps (l+i+1) a.down < M/2 ∧
      weightUnit*counts (l+i+1) a.pos+a.high*counts (l+i+1) [a.d] < M/2 ∧
      weightUnit+weightUnit*counts (l+i+1) a.neg+jumps (l+i+1) a.up < M/2 := by
    have he : l+i+1 ≤ 400000 := by omega
    have hp := (counts_bound _ a.pos).trans (Nat.mul_le_mul h1 he)
    have hn := (counts_bound _ a.neg).trans (Nat.mul_le_mul h2 he)
    have hs := (counts_bound _ [a.d]).trans (Nat.mul_le_mul (Nat.le_refl _) he)
    have hx := Nat.mul_le_mul h3 hs
    have hy := Nat.mul_le_mul h4 hs
    have hm := (jumps_le _ _ he a.down).trans h5
    have hn' := (jumps_le _ _ he a.up).trans h6
    simp only [List.length_cons,List.length_nil,zero_add,one_mul] at hx hy
    unfold weightUnit M at *
    omega
  unfold check at ok
  dsimp only at ok
  rw [Bool.and_eq_true,tracks_eq hl h1,tracks_eq hl h2,
    tracks_eq hl (show [a.d].length ≤ 2048 by simp),← enc_const,packed_eq,packed_eq,
    enc_scale,enc_scale,enc_scale,enc_scale] at ok
  simp only [enc_plus] at ok
  let i := t-l-1
  have hi : i < h := by unfold i; omega
  have eq : t = l+i+1 := by unfold i; omega
  have lo := mask_spec (by decide : 0 ≤ M/2)
    (fun i hi => by have := (bounds i hi).2.2; omega)
    (fun i hi => (bounds i hi).1) ok.1 i hi
  have up := mask_spec (by decide : 0 ≤ M/2)
    (fun i hi => (bounds i hi).2.1)
    (fun i hi => (bounds i hi).2.2) ok.2 i hi
  rw [eq]
  simp only [Nat.zero_add] at lo up
  exact ⟨lo,up⟩

end PsiCheck
end

section -- PsiCheckTable
-- The coefficient table of the sharp psi bounds: the Moebius function up to 3617, one fractional weight at
-- 3618, and the places where the sweep needs a correction (Chebyshev weights of Diamond and Erdos).
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The correction places are taken from that file. The two long lists of places written there are the
-- places with Moebius value 1 and -1, and are computed here.

namespace PsiCheck
open GreedyCover (force)

/-- Goes through the numbers `n` from 2 to 3617 and keeps three bit masks over `d = n - 1`: `n` has a
prime divisor, `n` has an odd number of prime divisors, `n` has a square divisor. It returns the last two. -/
def moebiusSieve : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ odd square => (odd,square))
    fun left next some odd square =>
      let n := 3617-left
      cond (Nat.beq (some &&& 1 <<< (n-1)) 0)
        (let every (p : ℕ) := ramp p (Nat.log2 (3617/p)+1) (1 <<< (p-1))
         force (some ||| every n) fun some => force (odd ^^^ every n) fun odd =>
           force (square ||| cond (Nat.ble n 60) (every (n*n)) 0) fun square => next some odd square)
        (next some odd square)

/-- The positions below 3617 of the one bits of a number. -/
def bitPlaces (mask : ℕ) : List ℕ :=
  Nat.rec [] (fun d l => cond (Nat.beq (mask &&& 1 <<< d) 0) l (d :: l)) 3617

/-- The places `d` below 3617 with Moebius value -1 at `d+1` (if `minus`) or 1 (if not). -/
def moebiusPlaces (minus : Bool) : List ℕ :=
  let masks := moebiusSieve 3616 0 0 0
  let all := 1 <<< 3617 - 1
  bitPlaces (cond minus (masks.1 ^^^ (masks.1 &&& masks.2)) (all ^^^ (all &&& (masks.1 ||| masks.2))))

/-- The coefficient system with M = 3618 that gives the sharp bounds of psi: Moebius weights below 3618,
a weight near 30582009.5 / 2^30 at 3618, and the corrections below and above. -/
def moebiusSystem : PsiCoefficientSystem := ⟨3617,30582009,30582010,
  moebiusPlaces false,moebiusPlaces true,
  [3667,8553,11761,14513].map (·,1043159815) ++
  [
    3669,4579,4602,4633,4713,4714,4758,4763,4765,4766,4771,4777,4778,4781,4843,4845,4846,4847,
    4849,4853,4857,4863,4885,8557,8561,8572,11763,14311,14373,14377,14382,14383,14394,14395,14517,
    14527,14531].map (·,weightUnit),
  [3618,9932,13151,15923,182965].map (·,30582010) ++ (180569,302448626) ::
  [
    3619,3621,3633,3634,3638,3691,3730,3731,3733,3858,3926,3934,3945,4091,4093,4094,4099,6311,
    6323,6366,6367,6369,6986,6987,7013,7021,10295,10311,10313,10331,10333,13180,13183,13185,13187,
    15928,180570,182970,182990,182999].map (·,weightUnit)⟩

/-- The table is small enough for the check program, as `check_sound` asks. -/
def moebiusSystem_bounded : systemBounded moebiusSystem := by
  unfold systemBounded
  decide +kernel

end PsiCheck
end

section -- PsiSharpBounds
-- The sharp bounds of psi (fact F1), from the coefficient table with M = 3618, the sweep of that table up to
-- 400,000 (taken here as the premise `swept`), the Stirling bounds and the simple bound psi x <= 1.12 x.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The method and constants follow that file; the proofs are rewritten and shortened with lemmas of Mathlib.

noncomputable section
open Real Finset Chebyshev PsiCheck
open ArithmeticFunction (vonMangoldt)
namespace H2Proof

/-- The fixed point unit in which the logarithms and reciprocals of the table are computed. -/
def logScale : ℕ := 1000000000000000000

/-- The sum of f j for j below m, by plain recursion, which the kernel computes much faster than a finite sum. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 fun j s => s+f j

/-- A whole number just below logScale times log n: the power of 2 below n, then ten terms of a series. -/
def logBelow (n:ℕ) : ℕ :=
  Nat.log2 n*693147180300000000+sumBelow (fun j =>
    2*logScale*(n-2^Nat.log2 n)^(2*j+1)/((2*j+1)*(n+2^Nat.log2 n)^(2*j+1))) 10

/-- A quotient of whole numbers differs by at most 1 from the real quotient. -/
theorem nat_div_bounds (a b:ℕ) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

/-- logScale times log n lies between the computed number and that number plus 500000000 n. -/
theorem log_enclosure (n:ℕ) (hn : 1 ≤ n) :
    (logBelow n:ℝ) ≤ logScale*log n ∧ (logScale:ℝ)*log n ≤ logBelow n+(500000000:ℕ)*n := by
  have low : 2^Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have high : n < 2^Nat.log2 n*2 := by
    rw [← pow_succ]
    exact Nat.lt_log2_self
  have eq : (logBelow n:ℝ) = Nat.log2 n*693147180300000000+∑ j ∈ range 10,
      ((2*logScale*(n-2^Nat.log2 n)^(2*j+1)/((2*j+1)*(n+2^Nat.log2 n)^(2*j+1)):ℕ):ℝ) := by
    have e (f : ℕ → ℕ) (m:ℕ) : sumBelow f m = ∑ j ∈ range m,f j := by
      induction m with
      | zero => rfl
      | succ m ih => rw [sum_range_succ,← ih]; rfl
    rw [logBelow,e,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
  have small : (Nat.log2 n:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_two_pow_self.trans_le low
  rw [eq]
  generalize Nat.log2 n = k at *
  have hp : (0:ℝ) < 2^k := by positivity
  have h1 : (2:ℝ)^k ≤ n := by exact_mod_cast low
  have h2 : (n:ℝ) < 2^k*2 := by exact_mod_cast high
  have hs : (0:ℝ) < (n:ℝ)+2^k := by positivity
  let u : ℝ := ((n:ℝ)-2^k)/((n:ℝ)+2^k)
  have u0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr h1) hs.le
  have u3 : u ≤ 1/3 := by rw [div_le_iff₀ hs]; linarith
  have split : log n = k*log 2+log ((1+u)/(1-u)) := by
    have e : (1+u)/(1-u) = n/2^k := by
      have : (n:ℝ)+2^k-((n:ℝ)-2^k) ≠ 0 := by linarith
      unfold u
      field_simp
      ring
    rw [e,log_div (by linarith) hp.ne',log_pow]
    ring
  have term (m:ℕ) :
      let q := 2*logScale*(n-2^k)^m/(m*(n+2^k)^m)
      (q:ℝ) ≤ 2*logScale*(u^m/m) ∧ 2*logScale*(u^m/m) ≤ (q:ℝ)+1 := by
    intro q
    have h := nat_div_bounds (2*logScale*(n-2^k)^m) (m*(n+2^k)^m)
    have e : ((2*logScale*(n-2^k)^m:ℕ):ℝ)/((m*(n+2^k)^m:ℕ):ℝ) = 2*logScale*(u^m/m) := by
      unfold u
      rw [div_pow]
      push_cast [Nat.cast_sub low]
      ring
    rwa [e] at h
  have lower := sum_le_sum (s := range 10) fun j _ => (term (2*j+1)).1
  have upper := sum_le_sum (s := range 10) fun j _ => (term (2*j+1)).2
  simp only [Nat.cast_add (2*_),Nat.cast_mul 2,Nat.cast_one,Nat.cast_ofNat] at lower upper
  rw [← mul_sum] at lower upper
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at upper
  have s0 : (0:ℝ) ≤ logScale := Nat.cast_nonneg _
  have a := mul_le_mul_of_nonneg_left (sum_range_le_log_div u0 (by linarith) 10) s0
  have b := mul_le_mul_of_nonneg_left (log_div_le_sum_range_add u0 (by linarith) 10) s0
  have rest : u^(2*10+1)/(1-u^2) ≤ (1/3)^(2*10+1)/(1-(1/3)^2) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ u0 u3 _) (by norm_num)
    have := pow_le_pow_left₀ u0 u3 2
    linarith
  have c := mul_le_mul_of_nonneg_left rest s0
  have es : (logScale:ℝ) = 1000000000000000000 := by norm_num [logScale]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have l1 := mul_le_mul_of_nonneg_left log_two_gt_d9.le k0
  have l2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le k0
  rw [split,Nat.cast_ofNat]
  rw [es] at a b c lower upper ⊢
  constructor <;> linarith

/-- The places d with weight 1 at d+1. -/
def plusPlaces : Multiset ℕ := moebiusSystem.pos

/-- The places d with weight -1 at d+1. -/
def minusPlaces : Multiset ℕ := moebiusSystem.neg

/-- The sum over the places d of f(d+1)/(d+1), each quotient rounded down. -/
def scaledShares (f : ℕ → ℕ) (ds : Multiset ℕ) : ℕ := (ds.map fun d => f (d+1)/(d+1)).sum

/-- Rounded sums enclose the real sum of f(d+1)/(d+1), if logScale times f n is at least l n and
at most l n plus e n. -/
theorem shares_bounds {l : ℕ → ℕ} {f : ℕ → ℝ} (e:ℕ)
    (hf : ∀ n,1 ≤ n → (l n:ℝ) ≤ logScale*f n ∧ (logScale:ℝ)*f n ≤ l n+e*n) (ds : Multiset ℕ) :
    (scaledShares l ds:ℝ) ≤ logScale*(ds.map fun d => f (d+1)/(d+1:ℕ)).sum ∧
    (logScale:ℝ)*(ds.map fun d => f (d+1)/(d+1:ℕ)).sum ≤ scaledShares l ds+(e+1)*ds.card := by
  induction ds using Multiset.induction with
  | empty => simp [scaledShares]
  | cons d ds ih =>
    have h0 := hf (d+1) (by omega)
    have q : (0:ℝ) < ((d+1:ℕ):ℝ) := Nat.cast_pos.mpr d.succ_pos
    have h1 := (nat_div_bounds (l (d+1)) (d+1)).1.trans (div_le_div_of_nonneg_right h0.1 q.le)
    have h2 := div_le_div_of_nonneg_right h0.2 q.le
    rw [add_div,mul_div_cancel_right₀ _ q.ne'] at h2
    have h3 := (nat_div_bounds (l (d+1)) (d+1)).2
    rw [mul_div_assoc] at h1 h2
    simp only [scaledShares,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add (l (d+1)/(d+1)),
      Nat.cast_add_one ds.card,mul_add] at ih ⊢
    constructor <;> linarith [ih.1,ih.2]

/-- The corrections below, with one more entry that covers every number above 400,000. -/
def allDown : List (ℕ × ℕ) :=
  (400001,weightUnit*1101+30582010-jumps 400000 moebiusSystem.down) :: moebiusSystem.down

/-- The corrections above, with one more entry that covers every number above 400,000. -/
def allUp : List (ℕ × ℕ) := (400001,weightUnit*1102-jumps 400000 moebiusSystem.up) :: moebiusSystem.up

/-- An upper bound, in units of a billionth, for the sum of weight over place of a list of corrections. -/
def jumpCost (ws : List (ℕ × ℕ)) : ℕ := (ws.map fun e => e.2*1000000000/(e.1*weightUnit)+1).sum

/-- All computed facts about the table: its lengths, the weight at 3618, the entropy constant
between 1.00026 and 1.00027, and the cost of the corrections. -/
def table_check :
    let P := plusPlaces
    let Q := minusPlaces
    let D := weightUnit*3618
    let one := fun _:ℕ => logScale
    P.card = 1100 ∧ Q.card = 1103 ∧
    (scaledShares one P+1100)*D+30582009*logScale ≤ scaledShares one Q*D ∧
    (scaledShares one Q+1103)*D ≤ scaledShares one P*D+30582010*logScale ∧
    100026*logScale*D+100000*((scaledShares logBelow P+500000001*1100)*D+
        30582010*(logBelow 3618+500000000*3618)) ≤ 100000*(scaledShares logBelow Q*D) ∧
    100000*((scaledShares logBelow Q+500000001*1103)*D) ≤
      100027*logScale*D+100000*(scaledShares logBelow P*D+30582009*logBelow 3618) ∧
    jumpCost allDown ≤ 9190000 ∧ jumpCost allUp ≤ 9360000 ∧
    (∀ e ∈ allDown,0 < e.1) ∧ (∀ e ∈ allUp,0 < e.1) := by decide +kernel

/-- The weight of the table at 3618: it makes the combination of the reciprocals vanish. -/
def lastWeight : ℝ := ((minusPlaces.map fun d => 1/((d+1:ℕ):ℝ)).sum-
  (plusPlaces.map fun d => 1/((d+1:ℕ):ℝ)).sum)*3618

/-- The combination of the values of F with the weights of the table. -/
def tableSum (F : ℕ → ℝ) : ℝ := (plusPlaces.map F).sum-(minusPlaces.map F).sum+lastWeight*F 3617

/-- The weight at 3618 lies between its two computed neighbours. -/
theorem weight_bounds : 30582009 ≤ (weightUnit:ℝ)*lastWeight ∧ (weightUnit:ℝ)*lastWeight ≤ 30582010 := by
  obtain ⟨hp,hq,h1,h2,-⟩ := table_check
  have h (ds : Multiset ℕ) := shares_bounds (l := fun _ => logScale) (f := fun _ => 1) 0 (by simp) ds
  have a := h plusPlaces
  have b := h minusPlaces
  rw [hp] at a
  rw [hq] at b
  unfold lastWeight
  generalize (plusPlaces.map fun d => 1/((d+1:ℕ):ℝ)).sum = p at a ⊢
  generalize (minusPlaces.map fun d => 1/((d+1:ℕ):ℝ)).sum = q at b ⊢
  have c1 := (Nat.cast_le (α := ℝ)).mpr h1
  have c2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_add,one_mul] at a b c1 c2
  have d : (0:ℝ) ≤ weightUnit*3618 := by clear * -; positivity
  have s : (0:ℝ) < logScale := by norm_num [logScale]
  constructor
  · refine le_of_mul_le_mul_left ?_ s
    linarith only [c1,mul_le_mul_of_nonneg_right a.2 d,mul_le_mul_of_nonneg_right b.1 d]
  · refine le_of_mul_le_mul_left ?_ s
    linarith only [c2,mul_le_mul_of_nonneg_right a.1 d,mul_le_mul_of_nonneg_right b.2 d]

/-- The weight at 3618 is between 0 and 1. -/
theorem weight_unit_interval : 0 ≤ lastWeight ∧ lastWeight ≤ 1 := by
  have h := weight_bounds
  norm_num only [weightUnit,Nat.cast_ofNat] at h
  constructor <;> linarith [h.1,h.2]

/-- The table combination of a difference is the difference of the combinations. -/
theorem tableSum_sub (F G : ℕ → ℝ) : tableSum (fun d => F d-G d) = tableSum F-tableSum G := by
  simp only [tableSum,Multiset.sum_map_sub]
  ring

/-- A constant factor can be taken out of the table combination. -/
theorem tableSum_mul (c : ℝ) (F : ℕ → ℝ) : tableSum (fun d => c*F d) = c*tableSum F := by
  simp only [tableSum,Multiset.sum_map_mul_left]
  ring

/-- Bounds of the table combination when every value lies between l and u. -/
theorem tableSum_bounds {F : ℕ → ℝ} {l u : ℝ} (h : ∀ d,l ≤ F d ∧ F d ≤ u) :
    1100*l-1103*u+lastWeight*l ≤ tableSum F ∧ tableSum F ≤ 1100*u-1103*l+lastWeight*u := by
  have key (ds : Multiset ℕ) : ds.card*l ≤ (ds.map F).sum ∧ (ds.map F).sum ≤ ds.card*u := by
    constructor
    · simpa using Multiset.card_nsmul_le_sum (s := ds.map F) (a := l) (by simpa using fun d _ => (h d).1)
    · simpa using Multiset.sum_le_card_nsmul (ds.map F) u (by simpa using fun d _ => (h d).2)
  obtain ⟨hp,hq,-⟩ := table_check
  have a := key plusPlaces
  have b := key minusPlaces
  rw [hp,Nat.cast_ofNat] at a
  rw [hq,Nat.cast_ofNat] at b
  have c := mul_le_mul_of_nonneg_left (h 3617).1 weight_unit_interval.1
  have d := mul_le_mul_of_nonneg_left (h 3617).2 weight_unit_interval.1
  unfold tableSum
  constructor <;> linarith [a.1,a.2,b.1,b.2]

/-- The combination of the reciprocals is zero, by the choice of the last weight. -/
theorem tableSum_reciprocal : tableSum (fun d => 1/((d+1:ℕ):ℝ)) = 0 := by
  unfold tableSum lastWeight
  ring

/-- The entropy constant of the table is between 1.00026 and 1.00027. -/
theorem entropy_bounds :
    100026/100000 ≤ -tableSum (fun d => log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ)) ∧
    -tableSum (fun d => log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ)) ≤ 100027/100000 := by
  obtain ⟨hp,hq,-,-,h1,h2,-⟩ := table_check
  have a := shares_bounds (f := fun n => log n) _ log_enclosure plusPlaces
  have b := shares_bounds (f := fun n => log n) _ log_enclosure minusPlaces
  rw [hp] at a
  rw [hq] at b
  have e (F : ℕ → ℝ) : -tableSum F = (minusPlaces.map F).sum-(plusPlaces.map F).sum-
      lastWeight*F 3617 := by
    unfold tableSum
    ring
  rw [e,show ((3617+1:ℕ):ℝ) = 3618 by norm_num]
  generalize (plusPlaces.map fun d => log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ)).sum = p at a ⊢
  generalize (minusPlaces.map fun d => log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ)).sum = q at b ⊢
  obtain ⟨t1,t2⟩ := log_enclosure 3618 (by norm_num)
  have c1 := (Nat.cast_le (α := ℝ)).mpr h1
  have c2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a b c1 c2
  push_cast only [Nat.cast_ofNat] at t1 t2
  obtain ⟨w1,w2⟩ := weight_bounds
  have d : (0:ℝ) ≤ weightUnit*3618 := by clear * -; positivity
  have s : (0:ℝ) < logScale*(weightUnit*3618) := by norm_num [logScale,weightUnit]
  have lo := mul_le_mul w1 t1 (Nat.cast_nonneg _) (le_trans (by norm_num) w1)
  have up := mul_le_mul w2 t2 ((Nat.cast_nonneg _).trans t1) (by norm_num)
  constructor
  · refine le_of_mul_le_mul_left ?_ s
    linarith only [c1,up,mul_le_mul_of_nonneg_right a.2 d,mul_le_mul_of_nonneg_right b.1 d]
  · refine le_of_mul_le_mul_left ?_ s
    linarith only [c2,lo,mul_le_mul_of_nonneg_right a.1 d,mul_le_mul_of_nonneg_right b.2 d]

/-- The combination of the counts of multiples of t is 1 up to the corrections, for every t from 1 on. -/
theorem count_near_one (swept : ∀ t:ℕ,1 ≤ t → t ≤ 400000 → middle moebiusSystem t) (t:ℕ) (ht : 1 ≤ t) :
    -((jumps t allDown:ℝ)/weightUnit) ≤ tableSum (fun d => ((t/(d+1):ℕ):ℝ))-1 ∧
    tableSum (fun d => ((t/(d+1):ℕ):ℝ))-1 ≤ (jumps t allUp:ℝ)/weightUnit := by
  have hp : (0:ℝ) < weightUnit := by norm_num [weightUnit]
  obtain ⟨w1,w2⟩ := weight_bounds
  rw [← neg_div,div_le_iff₀ hp,le_div_iff₀ hp]
  rcases le_or_gt t 400000 with h|h
  · have count (ds : List ℕ) : (counts t ds:ℝ) = (Multiset.map (fun d => ((t/(d+1):ℕ):ℝ)) ds).sum := by
      induction ds with
      | nil => simp [counts]
      | cons d ds ih => simp [counts,ih]
    obtain ⟨h1,h2⟩ := swept t ht h
    have e1 := (Nat.cast_le (α := ℝ)).mpr h1
    have e2 := (Nat.cast_le (α := ℝ)).mpr h2
    rw [show counts t [moebiusSystem.d] = t/3618 from rfl,show moebiusSystem.low = 30582009 from rfl] at e1
    rw [show counts t [moebiusSystem.d] = t/3618 from rfl,show moebiusSystem.high = 30582010 from rfl] at e2
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e1 e2
    rw [count,count,← plusPlaces,← minusPlaces] at e1 e2
    have n : ¬400001 ≤ t := by omega
    rw [allDown,allUp,jumps,jumps,if_neg n,if_neg n,zero_add,zero_add,tableSum,
      show 3617+1 = 3618 from rfl]
    have q : (0:ℝ) ≤ ((t/3618:ℕ):ℝ) := Nat.cast_nonneg _
    constructor
    · linarith only [e1,mul_le_mul_of_nonneg_right w1 q]
    · linarith only [e2,mul_le_mul_of_nonneg_right w2 q]
  have large (c:ℕ) (ws : List (ℕ × ℕ)) :
      c ≤ jumps t ((400001,c-jumps 400000 ws) :: ws) := by
    rw [jumps,if_pos (by omega : 400001 ≤ t)]
    have := jumps_le 400000 t (by omega) ws
    omega
  have d := (Nat.cast_le (α := ℝ)).mpr (large (weightUnit*1101+30582010) moebiusSystem.down)
  have u := (Nat.cast_le (α := ℝ)).mpr (large (weightUnit*1102) moebiusSystem.up)
  rw [← allDown] at d
  rw [← allUp] at u
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d u
  have bounds := tableSum_bounds (F := fun d => ((t/(d+1):ℕ):ℝ)-t*(1/((d+1:ℕ):ℝ)))
    (l := -1) (u := 0) (fun d => by
      have h := nat_div_bounds t (d+1)
      rw [mul_one_div]
      constructor <;> linarith [h.1,h.2])
  rw [tableSum_sub,tableSum_mul,tableSum_reciprocal,mul_zero,sub_zero] at bounds
  constructor
  · linarith only [d,w2,mul_le_mul_of_nonneg_right bounds.1 hp.le]
  · linarith only [u,mul_le_mul_of_nonneg_right bounds.2 hp.le]

/-- The von Mangoldt sum of the corrections is small, since each correction is a multiple of psi(x/j). -/
theorem jump_sum_le (ws : List (ℕ × ℕ)) (hw : ∀ e ∈ ws,0 < e.1) {x:ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((jumps (⌊x⌋₊/n) ws:ℝ)/weightUnit) ≤
      (jumpCost ws:ℝ)/1000000000*(112/100*x) := by
  induction ws with
  | nil => simp [jumps,jumpCost]
  | cons a ws ih =>
    obtain ⟨j,w⟩ := a
    rw [List.forall_mem_cons] at hw
    have hj : 0 < j := hw.1
    have eq : ∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((jumps (⌊x⌋₊/n) ((j,w)::ws):ℝ)/weightUnit) =
        w/(weightUnit:ℝ)*psi (x/j)+∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((jumps (⌊x⌋₊/n) ws:ℝ)/weightUnit) := by
      have e : Ioc 0 ⌊x/j⌋₊ = (Ioc 0 ⌊x⌋₊).filter (fun n => j ≤ ⌊x⌋₊/n) := by
        rw [Nat.floor_div_natCast]
        ext n
        have h : n*j ≤ ⌊x⌋₊ → n ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_right n hj).trans
        rcases n.eq_zero_or_pos with rfl|hn
        · simp
        rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hn,mul_comm j]
        exact ⟨fun a => ⟨⟨a.1,h a.2⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩
      rw [psi,e,sum_filter,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [jumps]
      split <;> push_cast <;> ring
    have hl := (nat_div_bounds (w*1000000000) (j*weightUnit)).2
    push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hl
    have cost : (w:ℝ)/weightUnit*(112/100*(x/j)) ≤
        (((w*1000000000/(j*weightUnit):ℕ):ℝ)+1)/1000000000*(112/100*x) := by
      calc
        _ = (w*1000000000/((j:ℝ)*weightUnit))/1000000000*(112/100*x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num)) (by positivity)
    have step := (mul_le_mul_of_nonneg_left (psi_all (x/j) (by positivity))
      (by positivity : (0:ℝ) ≤ w/(weightUnit:ℝ))).trans cost
    rw [eq,show jumpCost ((j,w)::ws) = w*1000000000/(j*weightUnit)+1+jumpCost ws by simp [jumpCost],
      Nat.cast_add (w*1000000000/(j*weightUnit)+1),Nat.cast_add_one,add_div,add_mul]
    exact add_le_add step (ih hw.2)

/-- F1: psi x is .9897768 x to 1.0105628 x up to a logarithmic error, from x = 1 on.
The premise `swept` is the result of the sweep of the table up to 400,000. -/
theorem psi_sharp_bounds (swept : ∀ t:ℕ,1 ≤ t → t ≤ 400000 → middle moebiusSystem t)
    {x:ℝ} (hx : 1 ≤ x) :
    (9897768/10000000:ℝ)*x-1103*(1+log x) ≤ psi x ∧
    psi x ≤ (10105628/10000000:ℝ)*x+1103*(1+log x) := by
  have x0 : 0 ≤ x := by linarith
  let fac := fun d:ℕ => logFactFn (x/((d+1:ℕ):ℝ))
  let model := fun d:ℕ => (x*log x-x)*(1/((d+1:ℕ):ℝ))-x*(log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ))
  have stirling := tableSum_bounds (F := fun d => fac d-model d) (l := -(log x)/2) (u := log x/2+1)
    (fun d => by
      have q : (0:ℝ) < ((d+1:ℕ):ℝ) := Nat.cast_pos.mpr d.succ_pos
      have e : model d = x/((d+1:ℕ):ℝ)*log (x/((d+1:ℕ):ℝ))-x/((d+1:ℕ):ℝ) := by
        unfold model
        rw [log_div (by linarith) q.ne']
        ring
      rw [e]
      exact stirling_bounds (div_pos (by linarith) q)
        (div_le_self x0 (Nat.one_le_cast.mpr d.succ_pos)) hx)
  have main : tableSum model = x*-tableSum (fun d => log ((d+1:ℕ):ℝ)/((d+1:ℕ):ℝ)) := by
    rw [tableSum_sub,tableSum_mul,tableSum_mul,tableSum_reciprocal]
    ring
  rw [tableSum_sub,main] at stirling
  have moved : tableSum fac-psi x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*(tableSum (fun d => ((⌊x⌋₊/n/(d+1):ℕ):ℝ))-1) := by
    rw [show fac = fun d => ∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((⌊x⌋₊/n/(d+1):ℕ):ℝ) from
      funext fun d => logFactFn_div_eq_sum x (d+1),psi]
    simp only [tableSum,Multiset.sum_map_sum,Multiset.sum_map_mul_left,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have near (n:ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) := count_near_one swept (⌊x⌋₊/n)
    ((Nat.one_le_div_iff (mem_Ioc.mp hn).1).mpr (mem_Ioc.mp hn).2)
  obtain ⟨-,-,-,-,-,-,cd,cu,gd,gu⟩ := table_check
  have below : -(∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((jumps (⌊x⌋₊/n) allDown:ℝ)/weightUnit)) ≤
      tableSum fac-psi x := by
    rw [moved,← sum_neg_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (near n hn).1 ArithmeticFunction.vonMangoldt_nonneg
  have above : tableSum fac-psi x ≤
      ∑ n ∈ Ioc 0 ⌊x⌋₊,vonMangoldt n*((jumps (⌊x⌋₊/n) allUp:ℝ)/weightUnit) := by
    rw [moved]
    exact sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (near n hn).2 ArithmeticFunction.vonMangoldt_nonneg
  have down := (jump_sum_le allDown gd x0).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr cd) (by norm_num)) (by positivity))
  have up := (jump_sum_le allUp gu x0).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr cu) (by norm_num)) (by positivity))
  rw [Nat.cast_ofNat] at down up
  obtain ⟨e1,e2⟩ := entropy_bounds
  have m1 := mul_le_mul_of_nonneg_left e1 x0
  have m2 := mul_le_mul_of_nonneg_left e2 x0
  obtain ⟨w0,w1⟩ := weight_unit_interval
  have l0 := log_nonneg hx
  have wl := mul_le_mul_of_nonneg_right w1 l0
  constructor <;> linarith [stirling.1,stirling.2]

end H2Proof
end
end

section -- PsiSweep
-- The sweep of the coefficient table with M = 3618 up to 400,000: the computed half of the sharp psi bounds.
-- It runs the check program of PsiCheckProgram on 97 blocks of 4096 numbers and a last block of 2688 numbers,
-- one block in each theorem, so that a kernel holds the numbers of one block at a time.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.

namespace PsiCheck

/-- The check program says yes on the 4096 numbers of block number `i`. -/
abbrev BlockPasses (i:ℕ) : Prop := check moebiusSystem (4096*i) 4096 = true

-- The block theorems stand in `mutual` blocks, although none uses another: the compiler handles theorems that
-- stand alone in parallel, and with that many big kernel checks at once the computer runs out of memory. There are
-- several `mutual` blocks, because one block has one limit of heartbeats for all its theorems.
mutual
def sweep_block_0 : BlockPasses 0 := by decide +kernel
def sweep_block_1 : BlockPasses 1 := by decide +kernel
def sweep_block_2 : BlockPasses 2 := by decide +kernel
def sweep_block_3 : BlockPasses 3 := by decide +kernel
def sweep_block_4 : BlockPasses 4 := by decide +kernel
def sweep_block_5 : BlockPasses 5 := by decide +kernel
def sweep_block_6 : BlockPasses 6 := by decide +kernel
def sweep_block_7 : BlockPasses 7 := by decide +kernel
def sweep_block_8 : BlockPasses 8 := by decide +kernel
def sweep_block_9 : BlockPasses 9 := by decide +kernel
def sweep_block_10 : BlockPasses 10 := by decide +kernel
def sweep_block_11 : BlockPasses 11 := by decide +kernel
def sweep_block_12 : BlockPasses 12 := by decide +kernel
def sweep_block_13 : BlockPasses 13 := by decide +kernel
def sweep_block_14 : BlockPasses 14 := by decide +kernel
def sweep_block_15 : BlockPasses 15 := by decide +kernel
end
mutual
def sweep_block_16 : BlockPasses 16 := by decide +kernel
def sweep_block_17 : BlockPasses 17 := by decide +kernel
def sweep_block_18 : BlockPasses 18 := by decide +kernel
def sweep_block_19 : BlockPasses 19 := by decide +kernel
def sweep_block_20 : BlockPasses 20 := by decide +kernel
def sweep_block_21 : BlockPasses 21 := by decide +kernel
def sweep_block_22 : BlockPasses 22 := by decide +kernel
def sweep_block_23 : BlockPasses 23 := by decide +kernel
def sweep_block_24 : BlockPasses 24 := by decide +kernel
def sweep_block_25 : BlockPasses 25 := by decide +kernel
def sweep_block_26 : BlockPasses 26 := by decide +kernel
def sweep_block_27 : BlockPasses 27 := by decide +kernel
def sweep_block_28 : BlockPasses 28 := by decide +kernel
def sweep_block_29 : BlockPasses 29 := by decide +kernel
def sweep_block_30 : BlockPasses 30 := by decide +kernel
def sweep_block_31 : BlockPasses 31 := by decide +kernel
end
mutual
def sweep_block_32 : BlockPasses 32 := by decide +kernel
def sweep_block_33 : BlockPasses 33 := by decide +kernel
def sweep_block_34 : BlockPasses 34 := by decide +kernel
def sweep_block_35 : BlockPasses 35 := by decide +kernel
def sweep_block_36 : BlockPasses 36 := by decide +kernel
def sweep_block_37 : BlockPasses 37 := by decide +kernel
def sweep_block_38 : BlockPasses 38 := by decide +kernel
def sweep_block_39 : BlockPasses 39 := by decide +kernel
def sweep_block_40 : BlockPasses 40 := by decide +kernel
def sweep_block_41 : BlockPasses 41 := by decide +kernel
def sweep_block_42 : BlockPasses 42 := by decide +kernel
def sweep_block_43 : BlockPasses 43 := by decide +kernel
def sweep_block_44 : BlockPasses 44 := by decide +kernel
def sweep_block_45 : BlockPasses 45 := by decide +kernel
def sweep_block_46 : BlockPasses 46 := by decide +kernel
def sweep_block_47 : BlockPasses 47 := by decide +kernel
end
mutual
def sweep_block_48 : BlockPasses 48 := by decide +kernel
def sweep_block_49 : BlockPasses 49 := by decide +kernel
def sweep_block_50 : BlockPasses 50 := by decide +kernel
def sweep_block_51 : BlockPasses 51 := by decide +kernel
def sweep_block_52 : BlockPasses 52 := by decide +kernel
def sweep_block_53 : BlockPasses 53 := by decide +kernel
def sweep_block_54 : BlockPasses 54 := by decide +kernel
def sweep_block_55 : BlockPasses 55 := by decide +kernel
def sweep_block_56 : BlockPasses 56 := by decide +kernel
def sweep_block_57 : BlockPasses 57 := by decide +kernel
def sweep_block_58 : BlockPasses 58 := by decide +kernel
def sweep_block_59 : BlockPasses 59 := by decide +kernel
def sweep_block_60 : BlockPasses 60 := by decide +kernel
def sweep_block_61 : BlockPasses 61 := by decide +kernel
def sweep_block_62 : BlockPasses 62 := by decide +kernel
def sweep_block_63 : BlockPasses 63 := by decide +kernel
end
mutual
def sweep_block_64 : BlockPasses 64 := by decide +kernel
def sweep_block_65 : BlockPasses 65 := by decide +kernel
def sweep_block_66 : BlockPasses 66 := by decide +kernel
def sweep_block_67 : BlockPasses 67 := by decide +kernel
def sweep_block_68 : BlockPasses 68 := by decide +kernel
def sweep_block_69 : BlockPasses 69 := by decide +kernel
def sweep_block_70 : BlockPasses 70 := by decide +kernel
def sweep_block_71 : BlockPasses 71 := by decide +kernel
def sweep_block_72 : BlockPasses 72 := by decide +kernel
def sweep_block_73 : BlockPasses 73 := by decide +kernel
def sweep_block_74 : BlockPasses 74 := by decide +kernel
def sweep_block_75 : BlockPasses 75 := by decide +kernel
def sweep_block_76 : BlockPasses 76 := by decide +kernel
def sweep_block_77 : BlockPasses 77 := by decide +kernel
def sweep_block_78 : BlockPasses 78 := by decide +kernel
def sweep_block_79 : BlockPasses 79 := by decide +kernel
end
mutual
def sweep_block_80 : BlockPasses 80 := by decide +kernel
def sweep_block_81 : BlockPasses 81 := by decide +kernel
def sweep_block_82 : BlockPasses 82 := by decide +kernel
def sweep_block_83 : BlockPasses 83 := by decide +kernel
def sweep_block_84 : BlockPasses 84 := by decide +kernel
def sweep_block_85 : BlockPasses 85 := by decide +kernel
def sweep_block_86 : BlockPasses 86 := by decide +kernel
def sweep_block_87 : BlockPasses 87 := by decide +kernel
def sweep_block_88 : BlockPasses 88 := by decide +kernel
def sweep_block_89 : BlockPasses 89 := by decide +kernel
def sweep_block_90 : BlockPasses 90 := by decide +kernel
def sweep_block_91 : BlockPasses 91 := by decide +kernel
def sweep_block_92 : BlockPasses 92 := by decide +kernel
def sweep_block_93 : BlockPasses 93 := by decide +kernel
def sweep_block_94 : BlockPasses 94 := by decide +kernel
def sweep_block_95 : BlockPasses 95 := by decide +kernel
end
mutual
def sweep_block_96 : BlockPasses 96 := by decide +kernel
def sweep_last_block : check moebiusSystem (4096*97) 2688 = true := by decide +kernel
end


/-- The two inequalities of the table hold for every number from 1 to the end of the first `i` blocks. -/
def SweptBlocks (i:ℕ) : Prop := ∀ t:ℕ,1 ≤ t → t ≤ 4096*i → middle moebiusSystem t

theorem swept_no_block : SweptBlocks 0 := fun t ht h => by omega

/-- A block that passes carries the sweep one block further. -/
theorem SweptBlocks.next {i:ℕ} (prev : SweptBlocks i) (ok : BlockPasses i)
    (hi : 4096*i+4096 ≤ 400000 := by decide) : SweptBlocks (i+1) := by
  intro t ht hu
  rcases le_or_gt t (4096*i) with h|h
  · exact prev t ht h
  exact check_sound moebiusSystem_bounded hi ok h (by omega)

/-- The sweep through all full blocks. -/
theorem swept_97_blocks : SweptBlocks 97 :=
  swept_no_block
    |>.next sweep_block_0 |>.next sweep_block_1 |>.next sweep_block_2 |>.next sweep_block_3
    |>.next sweep_block_4 |>.next sweep_block_5 |>.next sweep_block_6 |>.next sweep_block_7
    |>.next sweep_block_8 |>.next sweep_block_9 |>.next sweep_block_10 |>.next sweep_block_11
    |>.next sweep_block_12 |>.next sweep_block_13 |>.next sweep_block_14 |>.next sweep_block_15
    |>.next sweep_block_16 |>.next sweep_block_17 |>.next sweep_block_18 |>.next sweep_block_19
    |>.next sweep_block_20 |>.next sweep_block_21 |>.next sweep_block_22 |>.next sweep_block_23
    |>.next sweep_block_24 |>.next sweep_block_25 |>.next sweep_block_26 |>.next sweep_block_27
    |>.next sweep_block_28 |>.next sweep_block_29 |>.next sweep_block_30 |>.next sweep_block_31
    |>.next sweep_block_32 |>.next sweep_block_33 |>.next sweep_block_34 |>.next sweep_block_35
    |>.next sweep_block_36 |>.next sweep_block_37 |>.next sweep_block_38 |>.next sweep_block_39
    |>.next sweep_block_40 |>.next sweep_block_41 |>.next sweep_block_42 |>.next sweep_block_43
    |>.next sweep_block_44 |>.next sweep_block_45 |>.next sweep_block_46 |>.next sweep_block_47
    |>.next sweep_block_48 |>.next sweep_block_49 |>.next sweep_block_50 |>.next sweep_block_51
    |>.next sweep_block_52 |>.next sweep_block_53 |>.next sweep_block_54 |>.next sweep_block_55
    |>.next sweep_block_56 |>.next sweep_block_57 |>.next sweep_block_58 |>.next sweep_block_59
    |>.next sweep_block_60 |>.next sweep_block_61 |>.next sweep_block_62 |>.next sweep_block_63
    |>.next sweep_block_64 |>.next sweep_block_65 |>.next sweep_block_66 |>.next sweep_block_67
    |>.next sweep_block_68 |>.next sweep_block_69 |>.next sweep_block_70 |>.next sweep_block_71
    |>.next sweep_block_72 |>.next sweep_block_73 |>.next sweep_block_74 |>.next sweep_block_75
    |>.next sweep_block_76 |>.next sweep_block_77 |>.next sweep_block_78 |>.next sweep_block_79
    |>.next sweep_block_80 |>.next sweep_block_81 |>.next sweep_block_82 |>.next sweep_block_83
    |>.next sweep_block_84 |>.next sweep_block_85 |>.next sweep_block_86 |>.next sweep_block_87
    |>.next sweep_block_88 |>.next sweep_block_89 |>.next sweep_block_90 |>.next sweep_block_91
    |>.next sweep_block_92 |>.next sweep_block_93 |>.next sweep_block_94 |>.next sweep_block_95
    |>.next sweep_block_96

/-- The computed half of the sharp psi bounds: for every `t` from 1 to 400,000 the combination of counts of
multiples of the table is 1 up to its corrections. This is the premise of `psi_sharp_bounds`. -/
theorem sweep_up_to_400000 : ∀ t:ℕ,1 ≤ t → t ≤ 400000 → middle moebiusSystem t := by
  intro t ht hu
  rcases le_or_gt t (4096*97) with h|h
  · exact swept_97_blocks t ht h
  exact check_sound moebiusSystem_bounded (by decide) sweep_last_block h hu

end PsiCheck
end

section -- MertensFirstBound
-- The first Mertens bound: from e to the 20 on, the sum of Lambda(n)/n over n <= x is log x plus a constant, within .0892.
-- It is the first step from the sharp psi bounds to the prime product bounds.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The idea and the error terms follow mertens_first_explicit there; the proof is rewritten with lemmas of Mathlib.

noncomputable section
open Real Finset Chebyshev MeasureTheory
open ArithmeticFunction (vonMangoldt)
namespace H2Proof

/-- The sum of Lambda(n)/n over n up to x, the quantity of the first Mertens bound. -/
def lambdaOverNSum (x:ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n/(n:ℝ)

/-- From thirty million on the sharp psi bounds become plain linear bounds, without error terms. -/
theorem psi_linear
    (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + Real.log x) ≤ Chebyshev.psi x)
    (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + Real.log x))
    {y:ℝ} (hy : 30000000 ≤ y) : 989/1000*y ≤ psi y ∧ psi y ≤ 10113/10000*y := by
  have h := log_le_sub_one_of_pos (show 0 < y/2^25 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at h
  push_cast at h
  have := log_two_lt_d9
  have := low y (by linarith)
  have := up y (by linarith)
  constructor <;> linarith

/-- The first Mertens bound: lambdaOverNSum x - log x stays within .0892 of one constant for all x from e to the 20 on.
The second bound uses it through Abel summation. -/
theorem mertens_first
    (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + Real.log x) ≤ Chebyshev.psi x)
    (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + Real.log x)) :
    ∃ c:ℝ, ∀ x:ℝ, exp 20 ≤ x → |lambdaOverNSum x-log x-c| ≤ 892/10000 := by
  refine ⟨-1+10113/10000/32+(989/1000+10113/10000)/2*(log 16-∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m),fun x hx => ?_⟩
  have hx1 : 480000000 ≤ x := exp_20_low.trans hx
  have hx0 : 0 < x := by linarith
  have lin (y:ℝ) (hy : x/16 ≤ y) := psi_linear low up (y:=y) (by linarith)
  have hab : x/16 ≤ x := by linarith
  have hpos : ∀ t ∈ Set.Icc (x/16) x, 0 < t := fun t ht => by linarith [ht.1]
  set N := ⌊x⌋₊ with hN
  have hK : ⌊x/16⌋₊ = N/16 := by exact_mod_cast Nat.floor_div_natCast x 16
  have hm (m:ℕ) : ⌊x/m⌋₊ = N/m := Nat.floor_div_natCast x m
  have frac (n:ℕ) : 0 ≤ x/n-((N/n:ℕ):ℝ) ∧ x/n-((N/n:ℕ):ℝ) ≤ 1 := by
    have h1 := Nat.floor_le (div_nonneg hx0.le n.cast_nonneg)
    have h2 := Nat.lt_floor_add_one (x/n)
    rw [hm] at h1 h2
    constructor <;> linarith
  -- x times the sum is the logarithm of a factorial plus the fractional parts, cut at x/16.
  have split : x*lambdaOverNSum x = logFactFn x
      +∑ n ∈ Ioc 0 (N/16), vonMangoldt n*(x/n-((N/n:ℕ):ℝ))
      +(x*∑ n ∈ Ioc (N/16) N, vonMangoldt n/(n:ℝ)
        -∑ n ∈ Ioc (N/16) N, vonMangoldt n*((N/n:ℕ):ℝ)) := by
    have hT : logFactFn x = ∑ n ∈ Ioc 0 N, vonMangoldt n*((N/n:ℕ):ℝ) := by
      simpa using logFactFn_div_eq_sum x 1
    have hs := sum_Ioc_consecutive (fun n => vonMangoldt n*((N/n:ℕ):ℝ)) (Nat.zero_le _)
      (Nat.div_le_self N 16)
    have hs' := sum_Ioc_consecutive (fun n => vonMangoldt n/(n:ℝ)) (Nat.zero_le _)
      (Nat.div_le_self N 16)
    have e : ∑ n ∈ Ioc 0 (N/16), vonMangoldt n*(x/n-((N/n:ℕ):ℝ))
        = x*(∑ n ∈ Ioc 0 (N/16), vonMangoldt n/(n:ℝ))
          -∑ n ∈ Ioc 0 (N/16), vonMangoldt n*((N/n:ℕ):ℝ) := by
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [lambdaOverNSum,← hN,← hs',hT,← hs,e]
    ring
  have first : 0 ≤ ∑ n ∈ Ioc 0 (N/16), vonMangoldt n*(x/n-((N/n:ℕ):ℝ)) ∧
      ∑ n ∈ Ioc 0 (N/16), vonMangoldt n*(x/n-((N/n:ℕ):ℝ)) ≤ psi (x/16) := by
    refine ⟨sum_nonneg fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (frac n).1,?_⟩
    rw [psi,hK]
    exact sum_le_sum fun n _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (frac n).2
  have count : ∑ n ∈ Ioc (N/16) N, vonMangoldt n*((N/n:ℕ):ℝ)
      = ∑ m ∈ Icc 1 15, (psi (x/(m:ℕ))-psi (x/16)) := by
    have h1 : ∀ n ∈ Ioc (N/16) N, vonMangoldt n*((N/n:ℕ):ℝ)
        = ∑ m ∈ Icc 1 15, if n ≤ N/m then vonMangoldt n else 0 := by
      intro n hn
      rw [mem_Ioc] at hn
      have hn0 : 0 < n := by omega
      have h15 : N/n < 16 := by
        rw [Nat.div_lt_iff_lt_mul hn0]
        have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 16)).mp hn.1
        omega
      have hf : (Icc 1 15).filter (fun m => n ≤ N/m) = Icc 1 (N/n) := by
        ext m
        simp only [mem_filter,mem_Icc]
        have key : 1 ≤ m → (n ≤ N/m ↔ m ≤ N/n) := fun h => by
          rw [Nat.le_div_iff_mul_le h,Nat.le_div_iff_mul_le hn0,mul_comm]
        constructor
        · rintro ⟨⟨h,_⟩,h'⟩
          exact ⟨h,(key h).mp h'⟩
        · rintro ⟨h,h'⟩
          exact ⟨⟨h,by omega⟩,(key h).mpr h'⟩
      rw [← sum_filter,hf,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]
    rw [sum_congr rfl h1,sum_comm]
    refine sum_congr rfl fun m hm' => ?_
    rw [mem_Icc] at hm'
    have hf : (Ioc (N/16) N).filter (fun n => n ≤ N/m) = Ioc (N/16) (N/m) := by
      ext n
      have := Nat.div_le_self N m
      simp only [mem_filter,mem_Ioc]
      omega
    rw [← sum_filter,hf,psi,psi,hm,hK,← sum_Ioc_consecutive (fun n => vonMangoldt n)
      (Nat.zero_le (N/16)) (Nat.div_le_div_left (by omega : m ≤ 16) (by omega)),add_sub_cancel_left]
  have hinv : ContinuousOn (fun t:ℝ => (t^2)⁻¹) (Set.Icc (x/16) x) :=
    (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (hpos t ht).ne'
  have abel : ∑ n ∈ Ioc (N/16) N, vonMangoldt n/(n:ℝ)
      = x⁻¹*psi x-(x/16)⁻¹*psi (x/16)+∫ t in (x/16)..x, psi t*(t^2)⁻¹ := by
    have h := sum_mul_eq_sub_sub_integral_mul (𝕜 := ℝ) (f := fun t => t⁻¹) (a := x/16) (b := x)
      (fun n => vonMangoldt n) (by positivity) hab
      (fun t ht => differentiableAt_inv (hpos t ht).ne')
      (by rw [deriv_inv']; exact hinv.neg.integrableOn_Icc)
    simp only [← psi_eq_sum_Icc,deriv_inv] at h
    rw [intervalIntegral.integral_of_le hab,← hK,hN]
    rw [sum_congr rfl fun n _ => div_eq_inv_mul (vonMangoldt n) (n:ℝ),h,sub_eq_add_neg,
      ← integral_neg]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t => by ring))
  have integ : 989/1000*log 16 ≤ ∫ t in (x/16)..x, psi t*(t^2)⁻¹ ∧
      ∫ t in (x/16)..x, psi t*(t^2)⁻¹ ≤ 10113/10000*log 16 := by
    have hi : IntervalIntegrable (fun t => psi t*(t^2)⁻¹) volume (x/16) x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
        (psi_mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mul_continuousOn
          hinv isCompact_Icc
    have hl (a:ℝ) : ∫ t in (x/16)..x, a*t⁻¹ = a*log 16 := by
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos (by positivity) hx0,
        div_div_cancel₀ hx0.ne']
    have hc (a:ℝ) : IntervalIntegrable (fun t => a*t⁻¹) volume (x/16) x :=
      (ContinuousOn.intervalIntegrable_of_Icc hab
        (continuousOn_id.inv₀ fun t ht => (hpos t ht).ne')).const_mul a
    have e (a t:ℝ) (ht : 0 < t) : a*t⁻¹ = a*t*(t^2)⁻¹ := by field_simp
    rw [← hl,← hl]
    constructor
    · refine intervalIntegral.integral_mono_on hab (hc _) hi fun t ht => ?_
      rw [e _ t (hpos t ht)]
      exact mul_le_mul_of_nonneg_right (lin t ht.1).1 (by positivity)
    · refine intervalIntegral.integral_mono_on hab hi (hc _) fun t ht => ?_
      rw [e _ t (hpos t ht)]
      exact mul_le_mul_of_nonneg_right (lin t ht.1).2 (by positivity)
  have tail : 989/1000*x*(∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m) ≤ ∑ m ∈ Icc 2 16, psi (x/(m:ℕ)) ∧
      ∑ m ∈ Icc 2 16, psi (x/(m:ℕ)) ≤ 10113/10000*x*(∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m) := by
    have h (m:ℕ) (hm' : m ∈ Icc 2 16) : x/16 ≤ x/m := by
      rw [mem_Icc] at hm'
      exact div_le_div_of_nonneg_left hx0.le (by exact_mod_cast (by omega : 0 < m))
        (by exact_mod_cast hm'.2)
    rw [mul_sum,mul_sum]
    constructor <;> refine sum_le_sum fun m hm' => ?_ <;> rw [mul_one_div,mul_div_assoc]
    · exact (lin _ (h m hm')).1
    · exact (lin _ (h m hm')).2
  have shift : (∑ m ∈ Icc 1 15, (psi (x/(m:ℕ))-psi (x/16)))
      = psi x-16*psi (x/16)+∑ m ∈ Icc 2 16, psi (x/(m:ℕ)) := by
    rw [sum_sub_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul,
      ← insert_Icc_add_one_left_eq_Icc (by norm_num : 1 ≤ 15),sum_insert (by simp),
      sum_Icc_succ_top (b := 15) (by norm_num),Nat.cast_one,div_one]
    norm_num
    ring
  have total : x*lambdaOverNSum x = logFactFn x
      +∑ n ∈ Ioc 0 (N/16), vonMangoldt n*(x/n-((N/n:ℕ):ℝ))
      +x*(∫ t in (x/16)..x, psi t*(t^2)⁻¹)-∑ m ∈ Icc 2 16, psi (x/(m:ℕ)) := by
    rw [split,abel,count,shift]
    field_simp
    ring
  have st := stirling_bounds (t:=x) (z:=x) hx0 le_rfl (by linarith)
  have hlog : log x/2+1 ≤ x/10000 := by
    have h := log_le_sub_one_of_pos (div_pos hx0 (exp_pos 20))
    rw [log_div hx0.ne' (exp_ne_zero _),log_exp] at h
    have := div_le_div_of_nonneg_left hx0.le (by norm_num) exp_20_low
    linarith
  have hl0 := log_nonneg (show 1 ≤ x by linarith)
  have h16 : log 16 ≤ 2773/1000 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have hH : (∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m) ≤ 2381/1000 := by
    norm_num [sum_Icc_succ_top]
  generalize (∑ m ∈ Icc (2:ℕ) 16,(1:ℝ)/m) = H at tail hH ⊢
  have i1 := mul_le_mul_of_nonneg_left integ.1 hx0.le
  have i2 := mul_le_mul_of_nonneg_left integ.2 hx0.le
  have p := lin (x/16) le_rfl
  have k1 := mul_le_mul_of_nonneg_left (add_le_add h16 hH) hx0.le
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ hx0 <;>
    linarith [st.1,st.2,first.1,first.2,tail.1,tail.2,p.2]

end H2Proof
end
end

section -- PrimeProduct
-- The product of 1 - 1/p over the primes up to e to the t.
-- It stands in a file of its own, so that the stated prime facts and their users can share it.

-- The product of 1 - 1/p over the primes p up to e to the t.
/-- `rho_t = ∏_{p ≤ e^t prime} (1 - 1/p)` (the text of `FreePoint.mertensProduct`). -/
noncomputable def mertensProduct (t : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))
end

section -- MertensSecondBound
-- The second Mertens bound: from s = 20 on, t times the product over the primes up to e to the t hardly changes.
-- Together with the value of the limit, which is minus gamma in the logarithm, it gives the bounds F3 of the product.
-- Source: proofs/Erdos542.erdos_542.variants.only_two.R3.H4.R2.H2.lean of the project open-math-agents (lefttosolve2/open-math-agents), licence Apache-2.0.
-- The Abel summation follows mertens_second_explicit there; the prime power estimate is shorter.
/-
THE CHAIN FROM F1 TO F3. M t = mertensProduct t, gamma = Real.eulerMascheroniConstant, F1 = the sharp psi bounds.

1. mertens_first (parts/MertensFirstBound, premise F1): there is c with
   |sum of Lambda(n)/n over n <= x, - log x - c| <= .0892 for x >= e^20. The value of c is never used.

2. mertens_second (here, premise F1): for 20 <= s <= t
   |log (t * M t) - log (s * M s)| <= .182 / s.   At s = 20 this is .0091.
   No third bound is needed: M is the product over the primes up to e^t itself, so there is no step from
   primes below x to primes up to e^t and no loss of 1/e^t.

3. The constant (next file, no premise but 2): l = lim log (t * M t) is -gamma. Done in parts/MertensConstant.lean, in place of
   lines 4775 to 5790 of the source. By 2 the limit l exists (Cauchy) and |log (s * M s) - l| <= .182 / s.
   Put w p = -log (1 - 1/p) and B k = sum of w p over primes p <= e^k = -log (M k) (neg_log_mertens_product;
   M > 0 is mertens_product_pos), so B k = log k - l + o(1).
   For 0 < x < 1, x = exp (-s), take F x = sum over all primes of w p * x ^ (Nat.ceil (log p)).
   a) Take f 0 = 0 and f k = B k - B (k-1) - 1/k. The sum of f k over k <= K is B K - harmonic K, which tends
      to -l - gamma (Real.tendsto_harmonic_sub_log). Abel's limit theorem
      (Real.tendsto_tsum_powerSeries_nhdsWithin_lt) gives: sum f k * x^k tends to -l - gamma as x -> 1.
      This sum is F x + log (1 - x) (Real.hasSum_pow_div_log_of_abs_lt_one; B 0 = 0, as 1 is not prime).
   b) Take P s = sum of w p * p^(-s). Since log p <= ceil (log p) <= log p + 1: exp (-s) * P s <= F x <= P s.
   c) P s - (sum of -log (1 - p^(-1-s))) tends to 0 as s -> 0+: each term tends to 0 and is at most p^(-2) in size
      (tendsto_tsum_of_dominated_convergence).
   d) The second sum is log (zeta (1+s)) (riemannZeta_eulerProduct_exp_log), and this is -log s + o(1)
      (riemannZeta_residue_one). So P s = -log s + o(1), F x = -log s + o(1), and F x + log (1 - x) -> 0.
   Hence l = -gamma.

4. F3: by 2 and 3, |log (t * M t) + gamma| <= .182 / t <= .0091 for t >= 20. With g1 <= gamma <= g2 one needs
   g2 + .0091 <= .586996 = -log .555995 and g1 - .0091 >= .567227 >= -log .567096. The bracket
   .5767 <= gamma <= .57775 of the source (gamma_bracket) is enough.
-/

noncomputable section
open Real Finset Chebyshev MeasureTheory
open ArithmeticFunction (vonMangoldt)
namespace H2Proof

/-- The sum of Lambda(n)/(n log n) up to N is the sum of the terms p^(-k)/k over the prime powers p^k up to N. -/
theorem lambda_log_sum_eq_prime_powers (N:ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n/(n:ℝ)*(log n)⁻¹
      = ∑ p ∈ (range (N+1)).filter Nat.Prime, ∑ i ∈ range (Nat.log p N), (p:ℝ)⁻¹^(i+1)/(i+1) := by
  rw [sum_sigma']
  symm
  refine sum_bij_ne_zero (fun a _ _ => a.1^(a.2+1)) (fun a ha _ => ?_) (fun a ha _ b hb _ h => ?_)
    (fun n hn hne => ?_) (fun a ha _ => ?_)
  · simp only [mem_sigma,mem_filter,mem_range] at ha
    have hp := ha.1.2
    have hN : N ≠ 0 := by have := hp.two_le; omega
    exact mem_Ioc.mpr ⟨pow_pos hp.pos _,(Nat.pow_le_pow_right hp.pos ha.2).trans (Nat.pow_log_le_self _ hN)⟩
  · simp only [mem_sigma,mem_filter,mem_range] at ha hb
    obtain ⟨h1,h2⟩ := Nat.Prime.pow_inj ha.1.2 hb.1.2 h
    exact Sigma.ext h1 (heq_of_eq h2)
  · have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp fun h => hne (by
      rw [h,zero_div,zero_mul])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hkN := (mem_Ioc.mp hn).2
    have hpN : p ≤ N := (Nat.le_self_pow hk.ne' p).trans hkN
    have hlog : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hkN
    have hk1 : k-1+1 = k := by omega
    refine ⟨⟨p,k-1⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpN),hp⟩,
      mem_range.mpr (show k-1 < Nat.log p N by omega)⟩,?_,by simp only [hk1]⟩
    exact div_ne_zero (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)))
      (by positivity)
  · simp only [mem_sigma,mem_filter,mem_range] at ha
    have hp := ha.1.2
    have hl : log (a.1:ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hp0 : (a.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,log_pow,inv_pow]
    push_cast
    field_simp

/-- The part of -log(1 - x) after the first K terms of its series is not negative and at most x^(K+1). -/
theorem log_series_tail {x:ℝ} (hx : 0 ≤ x) (h2 : x ≤ 1/2) {K:ℕ} (hK : 1 ≤ K) :
    0 ≤ -log (1-x)-∑ i ∈ range K, x^(i+1)/(i+1) ∧
      -log (1-x)-∑ i ∈ range K, x^(i+1)/(i+1) ≤ x^(K+1) := by
  have h := (hasSum_nat_add_iff' K).mpr (hasSum_pow_div_log_of_abs_lt_one (x:=x)
    (by rw [abs_of_nonneg hx]; linarith))
  have g := (hasSum_geometric_of_lt_one hx (by linarith)).mul_left (x^(K+1)/2)
  refine ⟨h.nonneg fun n => by positivity,(hasSum_le (fun n => ?_) h g).trans ?_⟩
  · have hc : (2:ℝ) ≤ ((n+K:ℕ):ℝ)+1 := by exact_mod_cast (by omega : 2 ≤ n+K+1)
    rw [div_mul_eq_mul_div,← pow_add,show K+1+n = n+K+1 by omega]
    exact div_le_div_of_nonneg_left (by positivity) two_pos hc
  · have hi : (1-x)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    have := mul_le_mul_of_nonneg_left hi (show 0 ≤ x^(K+1)/2 by positivity)
    linarith

/-- The prime product is positive. It is needed to take its logarithm. -/
theorem mertens_product_pos (t:ℝ) : 0 < mertensProduct t := prod_pos fun p hp => by
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  rw [sub_pos,div_lt_one (by linarith)]
  exact h

/-- Minus the logarithm of the prime product, written as a sum over its primes. -/
theorem neg_log_mertens_product (t:ℝ) : -log (mertensProduct t)
    = ∑ p ∈ (range (⌊exp t⌋₊+1)).filter Nat.Prime, -log (1-(p:ℝ)⁻¹) := by
  rw [mertensProduct,log_prod fun p hp => ?_,← sum_neg_distrib]
  · simp only [one_div]
  · have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr h)).ne'

/-- The logarithm of the prime product and the Lambda sum up to z = e^s differ by at most 3 e^(-s/2).
The difference is made of the prime powers above z. -/
theorem prime_power_gap {s:ℝ} (hs : 20 ≤ s) :
    0 ≤ -log (mertensProduct s)-∑ n ∈ Ioc 0 ⌊exp s⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹ ∧
    -log (mertensProduct s)-∑ n ∈ Ioc 0 ⌊exp s⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹ ≤ 3/exp (s/2) := by
  have hq : exp (s/2)^2 = exp s := by rw [← exp_nat_mul]; push_cast; ring_nf
  have hq2 : 2 ≤ exp (s/2) := by linarith [add_one_le_exp (s/2)]
  set q := exp (s/2)
  set N := ⌊exp s⌋₊ with hN
  have hz := exp_pos s
  set P := (range (N+1)).filter Nat.Prime with hP
  have hfac (p:ℕ) (hp : p ∈ P) : Nat.Prime p ∧ (p:ℝ)⁻¹ ≤ 1/2 ∧ 1 ≤ Nat.log p N := by
    rw [hP,mem_filter,mem_range] at hp
    refine ⟨hp.2,?_,Nat.log_pos hp.2.one_lt (by omega)⟩
    rw [one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hp.2.two_le)
  rw [neg_log_mertens_product,← hN,← hP,lambda_log_sum_eq_prime_powers,← hP,← sum_sub_distrib]
  have tail (p:ℕ) (hp : p ∈ P) := log_series_tail (x:=(p:ℝ)⁻¹) (by positivity) (hfac p hp).2.1
    (hfac p hp).2.2
  refine ⟨sum_nonneg fun p hp => (tail p hp).1,?_⟩
  have term (p:ℕ) (hp : p ∈ P) : -log (1-(p:ℝ)⁻¹)-∑ i ∈ range (Nat.log p N), (p:ℝ)⁻¹^(i+1)/(i+1)
      ≤ min (exp s)⁻¹ ((p:ℝ)^2)⁻¹ := by
    refine (tail p hp).2.trans ?_
    have hpr := (hfac p hp).1
    have h1 : exp s ≤ (p:ℝ)^(Nat.log p N+1) := by
      refine (Nat.lt_floor_add_one _).le.trans ?_
      rw [← hN]
      exact_mod_cast Nat.lt_pow_succ_log_self hpr.one_lt N
    have h2 : (p:ℝ)^2 ≤ (p:ℝ)^(Nat.log p N+1) :=
      pow_le_pow_right₀ (by exact_mod_cast hpr.one_lt.le) (by have := (hfac p hp).2.2; omega)
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    rw [inv_pow]
    exact le_min (inv_anti₀ hz h1) (inv_anti₀ (pow_pos hp0 2) h2)
  set r := Nat.sqrt N
  have hr1 : (r:ℝ)^2 ≤ exp s := le_trans (by exact_mod_cast Nat.sqrt_le' N) (Nat.floor_le hz.le)
  have hr2 : exp s < ((r:ℝ)+1)^2 := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    rw [← hN]
    exact_mod_cast Nat.lt_succ_sqrt' N
  rw [← hq] at hr1 hr2
  have hrq : (r:ℝ) ≤ q := (sq_le_sq₀ r.cast_nonneg (by positivity)).mp hr1
  have hqr : q < (r:ℝ)+1 := (sq_lt_sq₀ (by positivity) (by positivity)).mp hr2
  have hr0 : (0:ℝ) < r := by linarith
  have hrN : r ≤ N := Nat.sqrt_le_self N
  have hsub : P ⊆ Ioc 0 N := fun p hp => by
    rw [hP,mem_filter,mem_range] at hp
    exact mem_Ioc.mpr ⟨hp.2.pos,by omega⟩
  refine (sum_le_sum term).trans ((sum_le_sum_of_subset_of_nonneg hsub
    fun p _ _ => le_min (by positivity) (by positivity)).trans ?_)
  rw [← sum_Ioc_consecutive _ (Nat.zero_le r) hrN]
  have small : ∑ n ∈ Ioc 0 r, min (exp s)⁻¹ ((n:ℝ)^2)⁻¹ ≤ 1/q := by
    refine (sum_le_sum fun n _ => min_le_left _ _).trans ?_
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← hq,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have large : ∑ n ∈ Ioc r N, min (exp s)⁻¹ ((n:ℝ)^2)⁻¹ ≤ 2/q := by
    refine (sum_le_sum fun n _ => min_le_right _ _).trans ?_
    refine (sum_Ioc_inv_sq_le_sub (by exact_mod_cast hr0.ne') hrN).trans ?_
    have h1 : (r:ℝ)⁻¹ ≤ 2/q := by
      rw [inv_eq_one_div,div_le_div_iff₀ hr0 (by positivity)]
      linarith
    linarith [inv_nonneg.mpr (N.cast_nonneg (α:=ℝ))]
  have : 1/q+2/q = 3/q := by ring
  linarith

/-- Abel summation of the first Mertens bound: the Lambda sum with weights 1/(n log n) between e^s and e^t
is log t - log s up to .1784/s. -/
theorem lambda_log_sum_window
    (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + Real.log x) ≤ Chebyshev.psi x)
    (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + Real.log x))
    {s t:ℝ} (hs : 20 ≤ s) (hst : s ≤ t) :
    |(∑ n ∈ Ioc 0 ⌊exp t⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹)
      -(∑ n ∈ Ioc 0 ⌊exp s⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹)-(log t-log s)| ≤ 1784/10000/s := by
  obtain ⟨c,hc⟩ := mertens_first low up
  set y := exp s with hy
  set x := exp t with hx
  have hyx : y ≤ x := exp_le_exp.mpr hst
  have hy0 : 0 < y := exp_pos s
  have hlog (u:ℝ) (hu : u ∈ Set.Icc y x) : 0 < u ∧ 20 ≤ log u := by
    have h0 : 0 < u := hy0.trans_le hu.1
    exact ⟨h0,(le_log_iff_exp_le h0).mpr ((exp_le_exp.mpr hs).trans hu.1)⟩
  have hd (u:ℝ) (hu : u ∈ Set.Icc y x) : HasDerivAt (fun v => (log v)⁻¹) (-u⁻¹/log u^2) u :=
    (hasDerivAt_log (hlog u hu).1.ne').fun_inv (by linarith [(hlog u hu).2])
  have hw : ContinuousOn (fun u => u⁻¹/log u^2) (Set.Icc y x) := by
    have h0 : ∀ u ∈ Set.Icc y x, u ≠ 0 := fun u hu => (hlog u hu).1.ne'
    exact (continuousOn_id.inv₀ h0).div ((continuousOn_log.mono h0).pow 2) fun u hu =>
      pow_ne_zero 2 (by linarith [(hlog u hu).2])
  set L := lambdaOverNSum with hL
  have hL0 (u:ℝ) : ∑ k ∈ Icc 0 ⌊u⌋₊, vonMangoldt k/(k:ℝ) = L u := by
    rw [hL,lambdaOverNSum,← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),sum_insert (by simp),
      Nat.cast_zero,div_zero,zero_add]
    rfl
  have hLm : Monotone L := fun a b h => sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right (Nat.floor_mono h))
    fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg n.cast_nonneg
  have hi : IntervalIntegrable (fun u => L u*(u⁻¹/log u^2)) volume y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyx).mpr <|
      (hLm.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mul_continuousOn hw isCompact_Icc
  have abel : (∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹)
      -(∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n/(n:ℝ)*(log n)⁻¹)
      = (log x)⁻¹*L x-(log y)⁻¹*L y+∫ u in y..x, L u*(u⁻¹/log u^2) := by
    have h := sum_mul_eq_sub_sub_integral_mul (𝕜 := ℝ) (f := fun u => (log u)⁻¹) (a := y) (b := x)
      (fun n => vonMangoldt n/(n:ℝ)) hy0.le hyx (fun u hu => (hd u hu).differentiableAt)
      ((hw.neg.congr fun u hu => by
        rw [(hd u hu).deriv,neg_div]; rfl).integrableOn_Icc)
    simp only [hL0] at h
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx),add_sub_cancel_left,
      intervalIntegral.integral_of_le hyx,sum_congr rfl fun n _ => mul_comm _ _,h,sub_eq_add_neg,
      ← integral_neg]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)
    rw [(hd u (Set.Ioc_subset_Icc_self hu)).deriv]
    ring
  -- The same integral for log u + d in place of L u has a closed form.
  have model (d:ℝ) : IntervalIntegrable (fun u => (log u+d)*(u⁻¹/log u^2)) volume y x ∧
      ∫ u in y..x, (log u+d)*(u⁻¹/log u^2) = (log t-d/t)-(log s-d/s) := by
    have hi' : IntervalIntegrable (fun u => (log u+d)*(u⁻¹/log u^2)) volume y x :=
      ContinuousOn.intervalIntegrable_of_Icc hyx <| ContinuousOn.mul
        ((continuousOn_log.mono fun u hu => (hlog u hu).1.ne').add continuousOn_const) hw
    refine ⟨hi',?_⟩
    have hG (u:ℝ) (hu : u ∈ Set.uIcc y x) : HasDerivAt (fun v => log (log v)-d*(log v)⁻¹)
        ((log u+d)*(u⁻¹/log u^2)) u := by
      rw [Set.uIcc_of_le hyx] at hu
      have h0 := (hlog u hu).1.ne'
      have h1 : log u ≠ 0 := by linarith [(hlog u hu).2]
      exact (((hasDerivAt_log h0).log h1).sub ((hd u hu).const_mul d)).congr_deriv
        (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi',hx,hy,log_exp,log_exp]
    ring
  have close (u:ℝ) (hu : y ≤ u) : log u+(c-892/10000) ≤ L u ∧ L u ≤ log u+(c+892/10000) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hc u ((exp_le_exp.mpr hs).trans hu))
    constructor <;> linarith
  have i1 := intervalIntegral.integral_mono_on hyx (model (c-892/10000)).1 hi fun u hu =>
    mul_le_mul_of_nonneg_right (close u hu.1).1
      (div_nonneg (inv_nonneg.mpr (hlog u hu).1.le) (sq_nonneg _))
  have i2 := intervalIntegral.integral_mono_on hyx hi (model (c+892/10000)).1 fun u hu =>
    mul_le_mul_of_nonneg_right (close u hu.1).2
      (div_nonneg (inv_nonneg.mpr (hlog u hu).1.le) (sq_nonneg _))
  rw [(model _).2] at i1 i2
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have edge (u v:ℝ) (hv : 0 < v) (h : exp v = u) (hu : y ≤ u) :
      1+(c-892/10000)/v ≤ (log u)⁻¹*L u ∧ (log u)⁻¹*L u ≤ 1+(c+892/10000)/v := by
    have hl : log u = v := by rw [← h,log_exp]
    have e (d:ℝ) : 1+d/v = v⁻¹*(v+d) := by field_simp
    have := close u hu
    rw [hl] at this ⊢
    rw [e,e]
    exact ⟨mul_le_mul_of_nonneg_left this.1 (inv_nonneg.mpr hv.le),
      mul_le_mul_of_nonneg_left this.2 (inv_nonneg.mpr hv.le)⟩
  have ex := edge x t ht0 hx.symm hyx
  have ey := edge y s hs0 hy.symm le_rfl
  have e : (1784:ℝ)/10000/s = 2*(892/10000)/s := by ring
  rw [abel,abs_le,e]
  simp only [add_div,sub_div,two_mul] at i1 i2 ex ey ⊢
  constructor <;> linarith [ex.1,ex.2,ey.1,ey.2]

/-- The second Mertens bound: from s = 20 on, log(t times the prime product) moves by at most .182/s.
It gives the limit of t times the product, and then F3. -/
theorem mertens_second
    (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + Real.log x) ≤ Chebyshev.psi x)
    (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + Real.log x))
    {s t:ℝ} (hs : 20 ≤ s) (hst : s ≤ t) :
    |log (t*mertensProduct t)-log (s*mertensProduct s)| ≤ 182/1000/s := by
  have w := abs_le.mp (lambda_log_sum_window low up hs hst)
  have gs := prime_power_gap hs
  have gt := prime_power_gap (hs.trans hst)
  have hmono : 3/exp (t/2) ≤ 3/exp (s/2) :=
    div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (exp_le_exp.mpr (by linarith))
  have small : 3/exp (s/2) ≤ 36/10000/s := by
    have h1 : exp 10*(s/20) ≤ exp (s/2) := by
      rw [show s/2 = 10+(s/2-10) by ring,exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (s/2-10)]) (exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right exp_10_low (show 0 ≤ s/20 by linarith)
    rw [div_le_div_iff₀ (exp_pos _) (by linarith)]
    linarith
  have e : (182:ℝ)/1000/s = 1784/10000/s+36/10000/s := by ring
  rw [log_mul (by linarith) (mertens_product_pos t).ne',
    log_mul (by linarith) (mertens_product_pos s).ne',abs_le,e]
  constructor <;> linarith [w.1,w.2,gs.1,gs.2,gt.1,gt.2]

end H2Proof
end
end

section -- MertensConstant
-- The limit of log (t times the product over the primes up to e to the t) is minus the Euler constant.
-- The limit l exists by the second Mertens bound. Put w n = Lambda n / (n log n). By Abel's limit theorem
-- the sum of w n * exp (-s) ^ ceil (log n) is -log (1 - exp (-s)) - l - gamma + o(1). By the Euler product the
-- sum of w n * n ^ (-s) is the logarithm of zeta at 1 + s, so it is -log s + o(1). The two sums are close.

open Real Finset Filter
open ArithmeticFunction hiding log
open scoped Topology
namespace H2Proof

/-- The term 1/(k p^(k(1+s))) at a prime power p^k, and zero elsewhere. -/
noncomputable def weight (s:ℝ) (n:ℕ) : ℝ := vonMangoldt n/log n*(n:ℝ)^(-(1+s))

/-- A term is not negative, and for positive s the terms have a finite sum. -/
theorem weight_facts (s:ℝ) : (∀ n, 0 ≤ weight s n) ∧ (0 < s → Summable (weight s)) := by
  have h (n:ℕ) : 0 ≤ weight s n :=
    mul_nonneg (div_nonneg vonMangoldt_nonneg (log_natCast_nonneg n))
      (rpow_nonneg n.cast_nonneg _)
  exact ⟨h,fun hs => Summable.of_nonneg_of_le h
    (fun n => mul_le_of_le_one_left (rpow_nonneg n.cast_nonneg _)
      (div_le_one_of_le₀ vonMangoldt_le_log (log_natCast_nonneg n)))
    (summable_nat_rpow.2 (by linarith))⟩

/-- The Euler product and the pole of zeta: the sum of the terms is -log s + o(1). -/
theorem weight_sum_add_log : Tendsto (fun s => (∑' n, weight s n)+log s) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun s:ℝ => 1+(s:ℂ)) (𝓝[>] 0) (𝓝[≠] 1) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf
      (tendsto_principal_principal.2 fun s (hs : 0 < s) => by simpa using hs.ne')
  have h := (riemannZeta_residue_one.comp hm).norm.log (by simp)
  rw [norm_one,log_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
  have p1 (p : Nat.Primes) : (1:ℝ) < (p:ℕ) := Nat.one_lt_cast.2 p.2.one_lt
  have r1 (p : Nat.Primes) : ((p:ℕ):ℝ)^(-(1+s)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (p1 p) (by linarith)
  have one (p : Nat.Primes) : HasSum (fun k:ℕ => weight s ((p:ℕ)^(k+1)))
      (-log (1-((p:ℕ):ℝ)^(-(1+s)))) := by
    refine (hasSum_pow_div_log_of_abs_lt_one
      (abs_lt.2 ⟨neg_one_lt_zero.trans_le (by positivity),r1 p⟩)).congr_fun fun k => ?_
    have hl : log (p:ℕ) ≠ 0 := (log_pos (p1 p)).ne'
    rw [weight,vonMangoldt_apply_pow k.succ_ne_zero,
      vonMangoldt_apply_prime p.2,Nat.cast_pow,log_pow,
      rpow_pow_comm (by positivity)]
    push_cast
    field_simp
  have zeta : riemannZeta (1+(s:ℂ)) = (exp (∑' n, weight s n) : ℂ) := by
    have powers := Nat.Primes.prodNatEquiv.hasSum_iff.2
      ((hasSum_subtype_iff_of_support_subset (s := {n | IsPrimePow n}) fun n hn =>
        vonMangoldt_ne_zero_iff.1 fun h => hn (by simp [weight,h])).2
        ((weight_facts s).2 hs).hasSum)
    rw [← riemannZeta_eulerProduct_exp_log (by simpa using hs),
      ← (powers.prod_fiberwise one).tsum_eq,Complex.ofReal_exp,Complex.ofReal_tsum]
    refine congrArg _ (tsum_congr fun p => ?_)
    rw [Complex.ofReal_neg,Complex.ofReal_log (by linarith [r1 p]),Complex.ofReal_sub,
      Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp only [Function.comp_apply,add_sub_cancel_left,zeta,← Complex.ofReal_mul,Complex.norm_real,
    norm_of_nonneg (mul_pos hs (exp_pos _)).le]
  rw [log_mul hs.ne' (exp_pos _).ne',log_exp,add_comm]

/-- Mertens' third theorem with its constant: log (t times the product over the primes up to e^t)
tends to minus the Euler constant. The premises are the prime facts F1. -/
theorem mertens_constant
    (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + log x) ≤ Chebyshev.psi x)
    (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + log x)) :
    Tendsto (fun t => log (t*mertensProduct t)) atTop (𝓝 (-eulerMascheroniConstant)) := by
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete
      (show CauchySeq fun t => log (t*mertensProduct t) from
        Metric.cauchySeq_iff'.2 fun ε hε => ⟨max 20 (1/ε),fun t ht => by
    have h := (div_le_iff₀ hε).1 (le_max_right 20 (1/ε))
    refine (mertens_second low up (le_max_left _ _) ht).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith⟩)
  set N := fun k:ℕ => ⌊exp k⌋₊ with hN
  have kk : Tendsto (fun k:ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have gap : Tendsto (fun k:ℕ => -log (mertensProduct k)-∑ n ∈ range (N k+1), weight 0 n) atTop (𝓝 0) := by
    have bound := kk.eventually ((eventually_ge_atTop (20:ℝ)).mono fun t ht => prime_power_gap ht)
    refine (squeeze_zero' (bound.mono fun k hk => hk.1) (bound.mono fun k hk => hk.2)
      (tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp (kk.atTop_div_const two_pos)))).congr
      fun k => ?_
    rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
      show weight 0 0 = 0 by simp [weight],zero_add]
    exact congrArg _ (sum_congr rfl fun n _ => by rw [weight,add_zero,rpow_neg_one]; ring)
  -- Abel: b k is the part of the sum with ceil (log n) = k, and f k = b k - 1/k.
  set c := fun n:ℕ => ⌈log n⌉₊ with hc
  set b := fun k:ℕ => ∑' n : c ⁻¹' {k}, weight 0 n with hb
  set f := fun k:ℕ => b k-(k:ℝ)⁻¹ with hf
  have hlim : Tendsto (fun K => ∑ k ∈ range K, f k) atTop (𝓝 (-l-eulerMascheroniConstant)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have h := ((hl.comp kk).neg.sub tendsto_harmonic_sub_log).sub gap
    rw [sub_zero] at h
    refine h.congr' ((eventually_ne_atTop 0).mono fun K hK => ?_)
    have le (n:ℕ) : n < N K+1 ↔ c n ≤ K := by
      rw [Nat.lt_succ_iff,hN,Nat.le_floor_iff (exp_pos _).le,hc,Nat.ceil_le]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [(exp_pos _).le]
      exact (log_le_iff_le_exp (by exact_mod_cast hn)).symm
    have part (k:ℕ) (hk : k ∈ range (K+1)) : b k = ∑ n ∈ range (N K+1) with c n = k, weight 0 n := by
      refine (tsum_congr_set_coe (weight 0) (t := ((range (N K+1)).filter (c · = k) : Set ℕ))
        (Set.ext fun n => ?_)).trans (Finset.tsum_subtype' _ _)
      have := mem_range.1 hk
      rw [Set.mem_preimage,Set.mem_singleton_iff,mem_coe,mem_filter,mem_range,le]
      omega
    simp only [Function.comp_apply,hf]
    rw [sum_sub_distrib,sum_congr rfl part,sum_fiberwise_of_maps_to
      fun n hn => mem_range.2 (Nat.lt_succ_of_le ((le n).1 (mem_range.1 hn))),
      sum_range_succ' (fun k:ℕ => (k:ℝ)⁻¹),log_mul (by exact_mod_cast hK) (mertens_product_pos _).ne']
    simp [harmonic]
    ring
  have hx : Tendsto (fun s => exp (-s)) (𝓝[>] (0:ℝ)) (𝓝[<] 1) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf
      (tendsto_principal_principal.2 fun s (hs : 0 < s) => exp_lt_one_iff.2 (neg_neg_of_pos hs))
  -- The Abel sum at exp (-s) goes to zero: it is close to the sum of the Euler product plus log s.
  have hid : Tendsto (fun s:ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := (((hid.mul weight_sum_add_log).sub ((continuous_mul_log.tendsto' 0 0 (by simp)).mono_left hid)).add weight_sum_add_log.norm).add hid
  norm_num at lim
  have e := tendsto_nhds_unique ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt hlim).comp hx)
    (squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => by
    have hP := (weight_facts s).2 hs
    set P := ∑' n, weight s n
    set x := exp (-s) with hxs
    have hx0 : 0 < x := exp_pos _
    have hx1 : x < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hs)
    have w0 := (weight_facts 0).1
    have between (n:ℕ) : x*weight s n ≤ weight 0 n*x^c n ∧
        weight 0 n*x^c n ≤ weight s n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [weight,hc]
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (log n)) hs.le
      have h2 := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (log_natCast_nonneg n)).le hs.le
      have e : weight s n = weight 0 n*exp (-(s*log n)) := by
        rw [weight,weight,add_zero,neg_add,rpow_add hn0,rpow_def_of_pos hn0 (-s),mul_neg,
          mul_comm s,mul_assoc]
      rw [e,mul_left_comm,hxs,← exp_add,← exp_nat_mul]
      constructor <;> refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (w0 n) <;> linarith
    have hw (n:ℕ) : 0 ≤ weight 0 n*x^c n := mul_nonneg (w0 n) (pow_nonneg hx0.le _)
    have sumF := Summable.of_nonneg_of_le hw (fun n => (between n).2) hP
    set F := ∑' n, weight 0 n*x^c n
    have sumB : HasSum (fun k => b k*x^k) F :=
      (sumF.hasSum.tsum_fiberwise c).congr_fun fun k => by
        simp only [hb]
        rw [← tsum_mul_right]
        exact tsum_congr fun n => by rw [show c n = k from n.2]
    have sumL : HasSum (fun k:ℕ => x^k/k) (-log (1-x)) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simpa using hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith,hx1⟩)
    have abel := ((sumB.sub sumL).congr_fun fun k =>
      (by simp only [hf]; ring : f k*x^k = b k*x^k-x^k/k)).tsum_eq
    have le : F ≤ P := sumF.tsum_le_tsum (fun n => (between n).2) hP
    have ge : x*P ≤ F := tsum_mul_left.symm.trans_le
      ((hP.mul_left _).tsum_le_tsum (fun n => (between n).1) sumF)
    -- 1 - x lies between s * x and s.
    have u : 1-s ≤ x := by linarith [add_one_le_exp (-s)]
    have a : log (1-x) ≤ log s := log_le_log (by linarith) (by linarith)
    have b : log s-s ≤ log (1-x) := by
      rw [le_log_iff_exp_le (by linarith),exp_sub,exp_log hs,div_le_iff₀ (exp_pos _),sub_mul,hxs,
        ← exp_add,neg_add_cancel,exp_zero,one_mul]
      linarith [add_one_le_exp s]
    have d := mul_le_mul_of_nonneg_right u ((tsum_nonneg hw).trans le)
    change ‖∑' k, f k*x^k‖ ≤ _
    simp only [Real.norm_eq_abs,abs_le,abel,sub_neg_eq_add]
    constructor <;> linarith [le_abs_self (P+log s),neg_abs_le (P+log s)]) lim)
  rwa [show l = -eulerMascheroniConstant by linarith] at hl

end H2Proof
end

section -- GammaBracket
open Real Finset

/-- The sum of 10^9/a, rounded down, is 10^9 times the harmonic number, with an error of at most 1 for each term. -/
theorem harmonic_scaled_bounds (n : ℕ) :
    ((∑ i ∈ range n, 10^9/(i+1) : ℕ) : ℝ) ≤ 10^9 * harmonic n ∧
      10^9 * harmonic n ≤ ((∑ i ∈ range n, 10^9/(i+1) : ℕ) : ℝ) + n := by
  have h : ∀ i : ℕ, ((10^9/(i+1) : ℕ) : ℝ) ≤ 10^9 * ((i+1 : ℕ) : ℝ)⁻¹ ∧
      10^9 * ((i+1 : ℕ) : ℝ)⁻¹ ≤ ((10^9/(i+1) : ℕ) : ℝ) + 1 := by
    intro i
    rw [← Nat.floor_div_eq_div (K := ℝ), ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum, Nat.cast_sum]
  refine ⟨sum_le_sum fun i _ => (h i).1, (sum_le_sum fun i _ => (h i).2).trans_eq ?_⟩
  simp [sum_add_distrib]

/-- The kernel adds the 1023 rounded terms. -/
def harmonic_scaled_value : ∑ i ∈ range 1023, 10^9/(i+1) = 7508198627 := by
  decide +kernel

/-- Euler's constant lies between harmonic 1023 - log 1024 and harmonic 1024 - log 1024; F3 of the Mertens product needs it. -/
theorem gamma_bracket :
    5764/10000 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 5778/10000 := by
  have hl := eulerMascheroniSeq_lt_eulerMascheroniConstant 1023
  have hu := eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  have hlog : log 1024 = 10 * log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, log_pow, Nat.cast_ofNat]
  rw [eulerMascheroniSeq, show ((1023:ℕ):ℝ) + 1 = 1024 by norm_num, hlog] at hl
  rw [eulerMascheroniSeq', if_neg (by decide), Nat.cast_ofNat, hlog, harmonic_succ] at hu
  push_cast at hu
  have h := harmonic_scaled_bounds 1023
  rw [harmonic_scaled_value] at h
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith [h.1, h.2, log_two_gt_d9, log_two_lt_d9]
end

section -- MertensProductBounds
-- The bounds F3: from t = 20 on, t times the product over the primes up to e to the t is between .555995 and .567096.
-- The second Mertens bound says how far this is from its limit, whose logarithm is minus the Euler constant.

open Real Filter
namespace H2Proof

variable
  (low : ∀ x : ℝ, 1 ≤ x → (9897768 / 10000000 : ℝ) * x - 1103 * (1 + log x) ≤ Chebyshev.psi x)
  (up : ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + log x))
include low up

/-- The logarithm of t times the product lies between -.5869 and -.5673, since it is within .0091 of minus
the Euler constant. Both bounds of F3 are the exponential of this. -/
theorem log_prime_product_bounds {t : ℝ} (ht : 20 ≤ t) :
    -(5869/10000) ≤ log (t*mertensProduct t) ∧ log (t*mertensProduct t) ≤ -(5673/10000) := by
  have h := le_of_tendsto ((mertens_constant low up).sub_const (log (t*mertensProduct t))).abs
    ((eventually_ge_atTop t).mono fun _ hu => mertens_second low up ht hu)
  have small : (182:ℝ)/1000/t ≤ 91/10000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have b := abs_le.1 (h.trans small)
  constructor <;> linarith [b.1, b.2, gamma_bracket.1, gamma_bracket.2]

/-- F3, lower side: t times the product is at least .555995, for t from 20 on. -/
theorem prime_product_lower {t : ℝ} (ht : 20 ≤ t) :
    (555995 / 1000000 : ℝ) ≤ t * mertensProduct t := by
  have h := (log_prime_product_bounds low up ht).1
  rw [le_log_iff_exp_le (mul_pos (by linarith) (mertens_product_pos t)), exp_neg] at h
  refine le_trans ?_ h
  rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
  refine (exp_bound' (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- F3, upper side: t times the product is at most .567096, for t from 20 on. -/
theorem prime_product_upper {t : ℝ} (ht : 20 ≤ t) :
    t * mertensProduct t ≤ (567096 / 1000000 : ℝ) := by
  have h := (log_prime_product_bounds low up ht).2
  rw [log_le_iff_le_exp (mul_pos (by linarith) (mertens_product_pos t)), exp_neg] at h
  refine h.trans ?_
  rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

end H2Proof
end

section -- PrimeFacts
-- The three facts about primes that the proof uses: bounds of psi (F1, F2) and of the prime product (F3).
-- This is the interface for the users: the proofs stand in the imported files.

namespace PrimeFacts

/-- F1, lower side: for x from 1 on, psi x is at least .9897768 x up to a logarithmic error.
It gives the sharp lower bounds for large numbers. -/
theorem psi_sharp_lower {x : ℝ} (hx : 1 ≤ x) :
    (9897768 / 10000000 : ℝ) * x - 1103 * (1 + Real.log x) ≤ Chebyshev.psi x :=
  (H2Proof.psi_sharp_bounds PsiCheck.sweep_up_to_400000 hx).1

/-- F1, upper side: for x from 1 on, psi x is at most 1.0105628 x up to a logarithmic error.
It gives the sharp upper bounds for large numbers. -/
theorem psi_sharp_upper {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (10105628 / 10000000 : ℝ) * x + 1103 * (1 + Real.log x) :=
  (H2Proof.psi_sharp_bounds PsiCheck.sweep_up_to_400000 hx).2

/-- F2, upper side: psi x is at most 1.12 x for every x from 0 on.
It is used where no error term may stand, also for small x. -/
theorem psi_coarse_upper {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (112 / 100 : ℝ) * x :=
  H2Proof.global_cheb.1 x hx

/-- F2, lower side: psi x is at least .9 x for x from 3333 on.
It is used for prime sums over windows that start low. -/
theorem psi_coarse_lower {x : ℝ} (hx : 3333 ≤ x) :
    (90 / 100 : ℝ) * x ≤ Chebyshev.psi x :=
  H2Proof.global_cheb.2 x hx

/-- F3, lower side: t times the product over the primes up to e to the t is at least .555995, for t from 20 on.
It bounds the share of numbers without small primes from below. -/
theorem prime_product_lower {t : ℝ} (ht : 20 ≤ t) :
    (555995 / 1000000 : ℝ) ≤ t * mertensProduct t :=
  H2Proof.prime_product_lower (fun _ => psi_sharp_lower) (fun _ => psi_sharp_upper) ht

/-- F3, upper side: t times the product over the primes up to e to the t is at most .567096, for t from 20 on.
It bounds the share of numbers without small primes from above. -/
theorem prime_product_upper {t : ℝ} (ht : 20 ≤ t) :
    t * mertensProduct t ≤ (567096 / 1000000 : ℝ) :=
  H2Proof.prime_product_upper (fun _ => psi_sharp_lower) (fun _ => psi_sharp_upper) ht

end PrimeFacts
end

section -- MertensWindow
-- Window sums of von Mangoldt terms and the prime product, from the facts of PrimeFacts by Abel summation.

/-!
The window sum `∑_{x<n≤y} Λ(n)/n` (`MertensWindow.window_upper`, `window_lower`) from the sharp bounds of `ψ` (F1), and the
bounds of `log 4 · ρ_t`, `ρ_t = mertensProduct t` (`LibraryBridge.mertensProduct_lower`, `mertensProduct_upper`) from F3.
`window_eq` is Abel summation: the sum is `ψ y / y - ψ x / x + ∫_x^y ψ t / t^2 dt`; the last term is bounded
by `integral_upper` and `integral_lower` from a bound of `ψ` of the form `a t ± b (1 + log t)`.
-/

open Finset MeasureTheory Chebyshev
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

namespace MertensWindow

/-- Abel summation: `∑_{x<n≤y} Λ(n)/n = ψ(y)/y - ψ(x)/x + ∫_x^y ψ(t)/t^2 dt`, for `0 < x ≤ y`. -/
theorem window_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ) = ψ y / y - ψ x / x + ∫ t in x..y, ψ t / t ^ 2 := by
  have hd : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun t => deriv_inv
  have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc x y) :=
    ((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Set.Icc x y) => pow_ne_zero 2 (hx.trans_le ht.1).ne').neg
  have h := sum_mul_eq_sub_sub_integral_mul (fun n : ℕ => Λ n) hx.le hxy
    (f := fun t : ℝ => t⁻¹) (fun t (ht : t ∈ Set.Icc x y) => differentiableAt_inv (hx.trans_le ht.1).ne')
    (hd ▸ hc.integrableOn_Icc)
  simp only [hd, ← psi_eq_sum_Icc] at h
  rw [← intervalIntegral.integral_of_le hxy] at h
  have e : ∀ t : ℝ, -(t ^ 2)⁻¹ * ψ t = -(ψ t / t ^ 2) := fun t => by rw [div_eq_inv_mul]; ring
  simp only [e, intervalIntegral.integral_neg, div_eq_inv_mul] at h ⊢
  linarith

/-- The model of the bound of `ψ t / t^2`, `a / t + b (1 + log t) / t^2`, can be integrated from `x` to `y`. -/
theorem model_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (a b : ℝ) :
    IntervalIntegrable (fun t => a / t + b * (1 + Real.log t) / t ^ 2) MeasureTheory.volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  have := (hx.trans_le (by simpa [hxy] using ht.1)).ne'
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp [this])

/-- The model of the bound of `ψ t / t^2`, `a / t + b (1 + log t) / t^2`, has the integral
`a log(y/x) + b ((2 + log x)/x - (2 + log y)/y)` from `x` to `y`. -/
theorem model_integral {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (a b : ℝ) :
    ∫ t in x..y, (a / t + b * (1 + Real.log t) / t ^ 2) =
      a * Real.log (y / x) + b * ((2 + Real.log x) / x - (2 + Real.log y) / y) := by
  have hp : ∀ t ∈ Set.uIcc x y, 0 < t := fun t ht => hx.trans_le (by simpa [hxy] using ht.1)
  have hd : ∀ t ∈ Set.uIcc x y, HasDerivAt (fun t => a * Real.log t - b * ((2 + Real.log t) / t))
      (a / t + b * (1 + Real.log t) / t ^ 2) t := by
    intro t ht
    have := (hp t ht).ne'
    have h : HasDerivAt (fun t => (2 + Real.log t) / t) ((t⁻¹ * t - (2 + Real.log t) * 1) / t ^ 2) t :=
      ((Real.hasDerivAt_log this).const_add 2).div (hasDerivAt_id t) this
    refine (((Real.hasDerivAt_log this).const_mul a).sub (h.const_mul b)).congr_deriv ?_
    field_simp
    ring
  have hi := model_integrable hx hxy a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, Real.log_div (hx.trans_le hxy).ne' hx.ne']
  ring

/-- `ψ t / t^2` can be integrated from `x` to `y`, because `ψ` is monotone. -/
theorem psi_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => ψ t / t ^ 2) MeasureTheory.volume x y := by
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc x y) :=
    (continuousOn_id.pow 2).inv₀ fun t ht =>
      pow_ne_zero 2 (hx.trans_le (by simpa [hxy] using ht.1)).ne'
  simpa only [div_eq_mul_inv] using (psi_mono.intervalIntegrable (μ := MeasureTheory.volume)).mul_continuousOn hc

/-- If `ψ t ≤ a t + b (1 + log t)` on `[x, y]`, then the integral of `ψ t / t^2` is at most the integral of the model. -/
theorem integral_upper {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ t ∈ Set.Icc x y, ψ t ≤ a * t + b * (1 + Real.log t)) :
    ∫ t in x..y, ψ t / t ^ 2 ≤ a * Real.log (y / x) + b * ((2 + Real.log x) / x - (2 + Real.log y) / y) := by
  rw [← model_integral hx hxy]
  refine intervalIntegral.integral_mono_on hxy (psi_integrable hx hxy) (model_integrable hx hxy a b) fun t ht => ?_
  have := hx.trans_le ht.1
  rw [div_add_div _ _ this.ne' (pow_ne_zero 2 this.ne'), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h t ht, pow_pos this 3]

/-- If `a t + b (1 + log t) ≤ ψ t` on `[x, y]`, then the integral of `ψ t / t^2` is at least the integral of the model. -/
theorem integral_lower {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ t ∈ Set.Icc x y, a * t + b * (1 + Real.log t) ≤ ψ t) :
    a * Real.log (y / x) + b * ((2 + Real.log x) / x - (2 + Real.log y) / y) ≤ ∫ t in x..y, ψ t / t ^ 2 := by
  rw [← model_integral hx hxy]
  refine intervalIntegral.integral_mono_on hxy (model_integrable hx hxy a b) (psi_integrable hx hxy) fun t ht => ?_
  have := hx.trans_le ht.1
  rw [div_add_div _ _ this.ne' (pow_ne_zero 2 this.ne'), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h t ht, pow_pos this 3]

/-- The window sum of `Λ(n)/n` over `x < n ≤ y`, for `1 ≤ x ≤ y`, is at most
`1.0105628 log(y/x) + .020786 + 1103 (3 + 2 log x) / x`. -/
theorem window_upper {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ) ≤ (10105628 / 10000000 : ℝ) * Real.log (y / x) + 20786 / 1000000
      + 1103 * (3 + 2 * Real.log x) / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : ψ y / y ≤ 10105628 / 10000000 + 1103 * (1 + Real.log y) / y :=
    (div_le_div_of_nonneg_right (PrimeFacts.psi_sharp_upper (by linarith)) hy0.le).trans_eq (by field_simp)
  have h2 : 9897768 / 10000000 - 1103 * (1 + Real.log x) / x ≤ ψ x / x :=
    (div_le_div_of_nonneg_right (PrimeFacts.psi_sharp_lower hx) hx0.le).trans_eq' (by field_simp)
  have h3 := integral_upper (a := 10105628 / 10000000) (b := 1103) hx0 hxy fun t ht =>
    PrimeFacts.psi_sharp_upper (hx.trans ht.1)
  rw [window_eq hx0 hxy]
  have : 0 ≤ 1 / y := by positivity
  ring_nf at h1 h2 h3 this ⊢
  linarith

/-- The window sum of `Λ(n)/n` over `x < n ≤ y`, for `1 ≤ x ≤ y`, is at least
`.9897768 log(y/x) - .020786 - 1103 (3 + 2 log x) / x`. -/
theorem window_lower {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (9897768 / 10000000 : ℝ) * Real.log (y / x) - 20786 / 1000000 - 1103 * (3 + 2 * Real.log x) / x
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 9897768 / 10000000 - 1103 * (1 + Real.log y) / y ≤ ψ y / y :=
    (div_le_div_of_nonneg_right (PrimeFacts.psi_sharp_lower (by linarith)) hy0.le).trans_eq' (by field_simp)
  have h2 : ψ x / x ≤ 10105628 / 10000000 + 1103 * (1 + Real.log x) / x :=
    (div_le_div_of_nonneg_right (PrimeFacts.psi_sharp_upper hx) hx0.le).trans_eq (by field_simp)
  have h3 := integral_lower (a := 9897768 / 10000000) (b := -1103) hx0 hxy fun t ht => by
    linarith [PrimeFacts.psi_sharp_lower (hx.trans ht.1)]
  rw [window_eq hx0 hxy]
  have : 0 ≤ 1 / y := by positivity
  ring_nf at h1 h2 h3 this ⊢
  linarith

end MertensWindow

-- A numeric lower bound for e to the 20.
/-- A numeric lower bound for `e^20`, used wherever a level `t ≥ 20` is turned into a size of `e^t`. -/
lemma WayTwoMertensBridge.exp_twenty_ge : (480000000 : ℝ) ≤ Real.exp 20 := by
  have : Real.exp 20 = Real.exp 1 ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (480000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 20 := by norm_num
    _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 20

namespace LibraryBridge

/-- Lower bound for `log 4 · ρ_t`, `t ≥ 20`: at least `.77077 / t`. -/
theorem mertensProduct_lower : ∀ t : ℝ, (20 : ℝ) ≤ t → (77077 / 100000 : ℝ) / t ≤ Real.log 4 * mertensProduct t := by
  intro t ht
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h := PrimeFacts.prime_product_lower ht
  rw [div_le_iff₀ (by linarith), h4]
  nlinarith [Real.log_two_gt_d9, mul_comm t (mertensProduct t)]

/-- Upper bound for `log 4 · ρ_t`, `t ≥ 20`: at most `.793 / t`. -/
theorem mertensProduct_upper : ∀ t : ℝ, (20 : ℝ) ≤ t → Real.log 4 * mertensProduct t ≤ (793 / 1000 : ℝ) / t := by
  intro t ht
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h := PrimeFacts.prime_product_upper ht
  rw [le_div_iff₀ (by linarith), h4]
  nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9, mul_comm t (mertensProduct t)]

end LibraryBridge
end

section -- PrimeWindowSum
-- The sum of reciprocals of the primes in a window for large n.

/-!
Lower bounds for the sum of `1 / q` over the primes `q` in `(n/8, n/2]`: `.99 / log n` from `n = 90001` on (from the coarse bounds
of `ψ`) and `1.34 / log n` from `n = 2^96` on (from the sharp bounds, through `MertensWindow.window_lower`).
Both go through `prime_sum_ge_window`: the prime powers in the window weigh at most `3.36 / √x`.
-/

open Finset Chebyshev
open ArithmeticFunction (vonMangoldt)

/-- `log 4` is at least `1.386`. -/
theorem log_four_ge : (1386 : ℝ) / 1000 ≤ Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_gt_d9]

/-- With `x = n/8`, the floors of `x` and `4x` are `n/8` and `n/2`. -/
theorem window_floors (n : ℕ) : ⌊(n : ℝ) / 8⌋₊ = n / 8 ∧ ⌊4 * ((n : ℝ) / 8)⌋₊ = n / 2 := by
  refine ⟨by rw [Nat.floor_div_ofNat, Nat.floor_natCast], ?_⟩
  rw [show 4 * ((n : ℝ) / 8) = (n : ℝ) / 2 by ring, Nat.floor_div_ofNat, Nat.floor_natCast]

/-- For `n ≥ 8192`, the primes in `(n/8, n/2]` have `∑ 1/q` at least
`(∑_{n/8<m≤n/2} Λ(m)/m - 3.36/√(n/8)) / log n`: the prime powers in the window weigh at most `3.36/√(n/8)` (from `ψ ≤ 1.12 x`). -/
theorem prime_sum_ge_window (n : ℕ) (hn : 8192 ≤ n) :
    ((∑ m ∈ Ioc (n / 8) (n / 2), vonMangoldt m / (m : ℝ)) - 336 / 100 / √((n : ℝ) / 8)) / Real.log n ≤
      ∑ q ∈ (Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℝ) / q := by
  obtain ⟨a, b⟩ := window_floors n
  have hnR : (8192 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) / 8 with hx
  have hx : 1024 ≤ x := by linarith
  have hL : Real.log (4 * x) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  rw [← a, ← b]
  generalize Real.log n = L at hL
  have hx0 : 0 < x := by linarith
  have hr : 0 < √x := Real.sqrt_pos.2 hx0
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hr32 : 32 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have e4 : √(4 * x) = 2 * √x := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hL0 : 0 < L := hL.trans_lt' (Real.log_pos (by linarith))
  -- the prime powers in the window weigh at most `(ψ (4x) - θ (4x)) / x`
  have hpow : ∑ m ∈ Ioc ⌊x⌋₊ ⌊4 * x⌋₊ with ¬m.Prime, vonMangoldt m / (m : ℝ) ≤ 336 / 100 / √x := by
    have h1 : ∑ m ∈ Ioc ⌊x⌋₊ ⌊4 * x⌋₊ with ¬m.Prime, vonMangoldt m / (m : ℝ)
        ≤ (ψ (4 * x) - θ (4 * x)) / x := by
      rw [psi_sub_theta_eq_sum_not_prime, sum_div]
      refine (sum_le_sum fun m hm => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _)))
        fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg hx0.le)
      rw [mem_filter, mem_Ioc] at hm
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hx0
        ((Nat.floor_lt hx0.le).1 hm.1.1).le
    have root : ∀ k : ℕ, 3 ≤ k → (4 * x) ^ (k : ℝ)⁻¹ ≤ √x / 2 := by
      intro k hk
      have h2 : 1 ≤ √x / 2 := by linarith
      rw [Real.rpow_inv_le_iff_of_pos (by linarith) (by linarith) (by positivity), Real.rpow_natCast]
      refine le_trans ?_ (pow_le_pow_right₀ h2 hk)
      nlinarith [mul_le_mul_of_nonneg_left hr32 hx0.le]
    have psi_root : ∀ y : ℝ, 0 ≤ y → y ≤ √x / 2 → ψ y ≤ 112 / 100 * (√x / 2) := fun y hy h =>
      (PrimeFacts.psi_coarse_upper hy).trans (by linarith)
    have p2 : ψ ((4 * x) ^ (2 : ℝ)⁻¹) ≤ 112 / 100 * (2 * √x) :=
      (PrimeFacts.psi_coarse_upper (by positivity)).trans_eq (by rw [← e4, Real.sqrt_eq_rpow, one_div])
    have p3 := psi_root _ (by positivity) ((root 3 le_rfl))
    have p5 := psi_root _ (by positivity) ((root 5 (by norm_num)))
    push_cast at p3 p5
    refine h1.trans ?_
    rw [div_le_div_iff₀ hx0 hr]
    refine (mul_le_mul_of_nonneg_right (show ψ (4 * x) - θ (4 * x) ≤ 336 / 100 * √x by
      linarith [psi_sub_theta_le_psi_add_psi_add_psi (4 * x)]) hr.le).trans_eq ?_
    rw [mul_assoc, hsq]
  have hprime : ∑ m ∈ Ioc ⌊x⌋₊ ⌊4 * x⌋₊ with m.Prime, vonMangoldt m / (m : ℝ)
      ≤ L * ∑ q ∈ (Ioc ⌊x⌋₊ ⌊4 * x⌋₊).filter Nat.Prime, (1 : ℝ) / q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [mem_filter, mem_Ioc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.2.pos
    have hq4 : (q : ℝ) ≤ 4 * x := (Nat.le_floor_iff (by linarith)).1 hq.1.2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hq.2, mul_one_div]
    exact div_le_div_of_nonneg_right ((Real.log_le_log hq0 hq4).trans hL) hq0.le
  have hsplit := sum_filter_add_sum_filter_not (Ioc ⌊x⌋₊ ⌊4 * x⌋₊) Nat.Prime
    (fun m : ℕ => vonMangoldt m / (m : ℝ))
  rw [div_le_iff₀' hL0]
  linarith

/-- For `n ≥ 90001` the reciprocals of the primes in `(n/8, n/2]` add up to at least `.99 / log n`.
It gives the free points their weight above the scan. -/
theorem prime_reciprocal_sum_window (n : ℕ) (hn : 90001 ≤ n) :
    (99 / 100 : ℝ) / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℝ) / q := by
  have hnR : (90001 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, b⟩ := window_floors n
  have hw := prime_sum_ge_window n (by omega)
  set x : ℝ := (n : ℝ) / 8 with hx
  have hx1 : (11250 : ℝ) ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg n)) hw
  have hr : 106 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : 336 / 100 / √x ≤ (336 / 100 / 106 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have hE := MertensWindow.window_eq hx0 (show x ≤ 4 * x by linarith)
  have hi := MertensWindow.integral_lower (a := 9 / 10) (b := 0) hx0 (show x ≤ 4 * x by linarith)
    fun t ht => by linarith [PrimeFacts.psi_coarse_lower (x := t) (by linarith [ht.1])]
  have hu := PrimeFacts.psi_coarse_upper hx0.le
  have hl := PrimeFacts.psi_coarse_lower (show (3333 : ℝ) ≤ 4 * x by linarith)
  have d1 : 9 / 10 ≤ ψ (4 * x) / (4 * x) := by rw [le_div_iff₀ (by linarith)]; linarith
  have d2 : ψ x / x ≤ 112 / 100 := by rw [div_le_iff₀ hx0]; linarith
  rw [mul_div_cancel_right₀ _ hx0.ne'] at hi
  rw [a, b] at hE
  linarith [log_four_ge]

/-- For `n ≥ 2^96` the reciprocals of the primes in `(n/8, n/2]` add up to at least `1.34 / log n`
(the sharp bounds of `ψ` give `1.351`). It gives the free points their weight above `2^96`. -/
theorem prime_reciprocal_sum_window_large (n : ℕ) (hn : 2 ^ 96 ≤ n) :
    (134 / 100 : ℝ) / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter Nat.Prime, (1 : ℝ) / q := by
  have hnR : (2 : ℝ) ^ 96 ≤ n := by exact_mod_cast hn
  obtain ⟨a, b⟩ := window_floors n
  have hw := prime_sum_ge_window n (by omega)
  set x : ℝ := (n : ℝ) / 8 with hx
  have hx1 : (10 : ℝ) ^ 12 ≤ x := by rw [hx]; linarith [(by norm_num : (10 : ℝ) ^ 13 ≤ 2 ^ 96)]
  have hx0 : 0 < x := by linarith
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg n)) hw
  have hr : 10 ^ 6 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hlx : Real.log x ≤ 2 * √x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx0)
    rw [Real.log_sqrt hx0.le] at this
    linarith
  have h1 : 336 / 100 / √x ≤ (336 / 100 / 10 ^ 6 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have h2 : 1103 * (3 + 2 * Real.log x) / x ≤ 1103 * 5 / 10 ^ 6 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]
    nlinarith only [hlx, hr, hsq, mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg x)]
  have hl := MertensWindow.window_lower (show 1 ≤ x by linarith) (show x ≤ 4 * x by linarith)
  rw [mul_div_cancel_right₀ _ hx0.ne', a, b] at hl
  linarith [log_four_ge]
end

section -- MultiplesSum
-- The weights on the multiples of a number add up to a weighted sum.

/-!
The weighted count of the multiples of `a` (`multiplesSum`), and its rewriting through the table function `coverSum` of WeightedSum:
the sum of `multiplesSum` over a set, and each single value, in the form that the chain steps use.
-/

-- The sum of the weights over the multiples of a up to n.
/-- the sum of `w m` over the multiples `m ≤ n` of `a`. -/
def multiplesSum (n a : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => a ∣ m), w m

/-! `W d t` is a table (first argument `gcd m P`, second argument `⌊q n / m⌋`; the preprint has `q = 6`).
`coverWeight q P n W m = W (gcd m P) (q * n / m) / m`, `coverSum q P W d t = ∑_{j ∈ [1, t/q]} W (gcd (d j) P) (t / j) / j`.
-/

-- The total of all point weights equals the weighted sum for divisor 1.
theorem sum_eq_coverSum (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) :
    ∑ m ∈ Finset.Icc 1 n, coverWeight q P n W m = coverSum q P W 1 (q * n) := by
  unfold coverSum coverWeight
  rw [Nat.mul_div_cancel_left n hq]
  simp only [one_mul]

-- The weight on the multiples of a equals a weighted sum divided by a.
theorem multiplesSum_eq_coverSum (q P n a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) (W : ℕ → ℕ → ℚ) :
    multiplesSum n a (coverWeight q P n W) = coverSum q P W (Nat.gcd a P) (q * n / a) / a := by
  have hfil : (Finset.Icc 1 n).filter (fun m => a ∣ m) = (Finset.Icc 1 (n / a)).image (fun j => a * j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le (by omega)]
        linarith [mul_comm a k]
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (by omega)] at h2
      refine ⟨⟨?_, ?_⟩, dvd_mul_right a k⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · linarith [mul_comm a k]
  have hdiv : q * n / a / q = n / a := by
    rw [Nat.div_div_eq_div_mul, mul_comm a q, Nat.mul_div_mul_left _ _ (by omega)]
  unfold multiplesSum coverSum
  rw [hfil, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h), hdiv,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  unfold coverWeight
  rw [gcd_of_gcd_mul, ← Nat.div_div_eq_div_mul]
  push_cast
  rw [div_div, mul_comm (a : ℚ) (j : ℚ)]
end

section -- FreePointClose
-- The closing argument that counts the free points in a prime window.

/-!
The closing argument: the ledger of the free points, the partition, the induction, and the two closing theorems
`close_without_windows` and `close_with_windows`.

`rough`, `roughSum`, `freeMertensProduct` and `excessExp` are defined here in `namespace FreePoint`, because this file
imports only Mathlib; `MertensWindow` and `WindowFrame` define the same text at the root.  `w2_partition`,
`w2_partition_exp` and `close_with_windows` are stated with the `FreePoint` copies; who applies them to the root
copies closes the gap by `show` (definitional equality).
-/

theorem fc_multiples_le (n : ℕ) (A : Finset ℕ)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (X : Finset ℕ) (hXA : ∀ a ∈ A, ∀ m ∈ X, ¬ a ∣ m) :
    ∑ a ∈ A, multiplesSum n a w ≤ ∑ m ∈ Finset.Icc 1 n \ X, w m := by
  unfold multiplesSum
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨a, ha, hm⟩ := hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      rw [Finset.mem_sdiff]
      exact ⟨hm1, fun hx => hXA a ha m hx hm2⟩
    · intro m _ _
      exact hw m
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨_, hm4⟩ := Finset.mem_filter.1 hm'
    rw [Finset.mem_Icc] at hm1
    have hl : Nat.lcm a b ∣ m := Nat.lcm_dvd hm2 hm4
    have := Nat.le_of_dvd (by omega) hl
    have := hA2 a ha b hb hab
    omega

-- The points in (n/8, n/2] coprime to P that no member of A other than itself divides.
/-- The free points: `m ∈ [1,n]`, `n < 8m`, `2m ≤ n`, coprime to `P`, a multiple of no member except itself. -/
def freePoints (n P : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n < 8 * m ∧ 2 * m ≤ n ∧ Nat.Coprime m P ∧ ∀ a ∈ A, a ∣ m → a = m)

-- A prime of the window that does not divide P is a free point.
theorem prime_mem_freePoints (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A) (m : ℕ) (hm : m.Prime)
    (h8 : n < 8 * m) (h2 : 2 * m ≤ n) (hP : ¬ m ∣ P) : m ∈ freePoints n P A := by
  unfold freePoints
  rw [Finset.mem_filter, Finset.mem_Icc]
  have := hm.pos
  refine ⟨⟨by omega, by omega⟩, h8, h2, (Nat.Prime.coprime_iff_not_dvd hm).2 hP, ?_⟩
  intro a ha hd
  rcases (Nat.dvd_prime hm).1 hd with h | h
  · exact absurd (h ▸ ha) h1
  · exact h

theorem w2_ledger (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s e K : ℚ)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : ∀ a ∈ A, 1 ≤ coverSum q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ coverSum q P W 1 (q * n / m))
    (h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n → 1 + e - K * a / n ≤ coverSum q P W 1 (q * n / a))
    (L : Finset ℕ) (hLA : L ⊆ A) (hLP : ∀ a ∈ L, Nat.Coprime a P) (hL8 : ∀ a ∈ L, 8 * a ≤ n) :
    ∑ a ∈ A, (1 : ℚ) / a + s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m +
      ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n) ≤ coverSum q P W 1 (q * n) := by
  set Fr := freePoints n P A with hFr
  set w := coverWeight q P n W with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => div_nonneg (hW _ _) (Nat.cast_nonneg m)
  have hFrf : ∀ m ∈ Fr, 1 ≤ m ∧ m ≤ n ∧ n < 8 * m ∧ 2 * m ≤ n ∧ Nat.Coprime m P ∧
      ∀ a ∈ A, a ∣ m → a = m := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨hm3, hm4⟩ := Finset.mem_Icc.1 hm1
    exact ⟨hm3, hm4, hm2⟩
  -- step 1: per member
  have step1 : ∀ a ∈ A, 1 / (a : ℚ) + ((if a ∈ Fr then s / a else 0) +
      (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0)) ≤ multiplesSum n a w := by
    intro a haA
    obtain ⟨ha1, han⟩ := hA1 a haA
    have hpos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
    rw [hw, multiplesSum_eq_coverSum q P n a hq ha1 W]
    by_cases haL : a ∈ L
    · have haF : a ∉ Fr := by
        intro hF
        have := (hFrf a hF).2.2.1
        have := hL8 a haL
        omega
      have hcop := hLP a haL
      have := h3 a hcop han
      rw [hcop.gcd_eq_one]
      simp only [haF, haL, ite_true, ite_false, zero_add]
      have e1 : 1 / (a : ℚ) + (1 / (a : ℚ)) * (e - K * a / n) = (1 + (e - K * a / n)) / a := by ring
      rw [e1]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · by_cases haF : a ∈ Fr
      · obtain ⟨_, _, hl8, hl2, hcop, _⟩ := hFrf a haF
        have := (h2 a hl8 hl2 hcop).2
        rw [hcop.gcd_eq_one]
        simp only [haF, haL, ite_true, ite_false, add_zero]
        rw [← add_div]
        exact div_le_div_of_nonneg_right this hpos.le
      · simp only [haF, haL, ite_false, add_zero]
        exact div_le_div_of_nonneg_right (h1 a haA) hpos.le
  have s1 : ∑ a ∈ A, (1 : ℚ) / a + (s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m +
      ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n)) ≤ ∑ a ∈ A, multiplesSum n a w := by
    have hLsum : ∑ a ∈ A, (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0) =
        ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hLA]
    have hFsum : ∑ a ∈ A, (if a ∈ Fr then s / (a : ℚ) else 0) =
        s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m := by
      rw [Finset.sum_ite_mem, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    calc ∑ a ∈ A, (1 : ℚ) / a + (s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m +
          ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n))
        = ∑ a ∈ A, (1 / (a : ℚ) + ((if a ∈ Fr then s / a else 0) +
            (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hLsum, hFsum]
      _ ≤ _ := Finset.sum_le_sum step1
  -- step 2
  have hXsub : Fr \ A ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨h1', h2', _⟩ := hFrf m hm1
    exact Finset.mem_Icc.2 ⟨h1', h2'⟩
  have hXA : ∀ a ∈ A, ∀ m ∈ Fr \ A, ¬ a ∣ m := by
    intro a ha m hm hdvd
    obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨_, _, _, _, _, hfree⟩ := hFrf m hm1
    exact hm2 (hfree a ha hdvd ▸ ha)
  have s2 := fc_multiples_le n A hA2 w hw0 (Fr \ A) hXA
  have s2' : ∑ m ∈ Finset.Icc 1 n \ (Fr \ A), w m + ∑ m ∈ Fr \ A, w m = ∑ m ∈ Finset.Icc 1 n, w m :=
    Finset.sum_sdiff hXsub
  have s3 : s * ∑ m ∈ Fr \ A, (1 : ℚ) / m ≤ ∑ m ∈ Fr \ A, w m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨hmpos, _, hl8, hl2, hcop, _⟩ := hFrf m hm1
    have hpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [hw]; unfold coverWeight
    rw [hcop.gcd_eq_one, mul_one_div]
    exact div_le_div_of_nonneg_right (h2 m hl8 hl2 hcop).1 hpos.le
  have s4 := Finset.sum_inter_add_sum_sdiff Fr A (fun m => (1 : ℚ) / m)
  have s5 : ∑ m ∈ Finset.Icc 1 n, w m = coverSum q P W 1 (q * n) := sum_eq_coverSum q P n hq W
  rw [Finset.inter_comm] at s4
  have : s * ∑ m ∈ Fr, (1 : ℚ) / m = s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m + s * ∑ m ∈ Fr \ A, (1 : ℚ) / m := by
    rw [← mul_add, s4]
  linarith

-- ===== the partition of the free points =====
section W2Partition
open Finset

noncomputable section
open Classical

namespace FreePoint
/-- `m` has no prime factor up to `T`. -/
def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

-- The sum of 1/m over the rough numbers m in (x/4, x].
def roughSum (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

end FreePoint
open FreePoint

theorem w2_partition (n : ℕ) (hn : 16 ≤ n) (P : ℕ) (hP : 0 < P) (T : ℝ)
    (hT : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ T) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) :
    roughSum T ((n : ℝ) / 2) ≤ (∑ m ∈ freePoints n P A, (1 : ℝ) / m) +
      ∑ a ∈ A.filter (fun a : ℕ => Nat.Coprime a P ∧ T < (n : ℝ) / (2 * a)),
        (1 / (a : ℝ)) * roughSum T ((n : ℝ) / (2 * a)) := by
  set A' := A.filter (fun a : ℕ => Nat.Coprime a P ∧ T < (n : ℝ) / (2 * a)) with hA'
  set S := (Finset.Icc 2 ⌊(n : ℝ) / 2⌋₊).filter
    (fun m : ℕ => (n : ℝ) / 2 < 4 * (m : ℝ) ∧ rough T m) with hS
  have hnR : (0 : ℝ) < n := by positivity
  -- rough numbers are coprime to P
  have hcop : ∀ m : ℕ, rough T m → Nat.Coprime m P := by
    intro m hm
    apply Nat.coprime_of_dvd
    intro p hp hpm hpP
    have := hm p hp hpm
    have := hT p hp hpP
    linarith
  -- floor characterisation
  have hfl : ∀ m : ℕ, m ∈ Finset.Icc 2 ⌊(n : ℝ) / 2⌋₊ ↔ 2 ≤ m ∧ 2 * m ≤ n := by
    intro m
    rw [Finset.mem_Icc, Nat.le_floor_iff (by positivity)]
    constructor
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_⟩
      have : (2 * m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_⟩
      have : (2 * m : ℝ) ≤ n := by exact_mod_cast h
      linarith
  set N := S.filter (fun m => ∃ a ∈ A, a ∣ m ∧ a ≠ m) with hN
  set F := S.filter (fun m => ¬ ∃ a ∈ A, a ∣ m ∧ a ≠ m) with hF
  have hsplit : roughSum T ((n : ℝ) / 2) = ∑ m ∈ F, (1 : ℝ) / m + ∑ m ∈ N, (1 : ℝ) / m := by
    unfold roughSum
    rw [← hS]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m => ¬ ∃ a ∈ A, a ∣ m ∧ a ≠ m)]
    simp only [not_not, hF, hN]
  have hFle : ∑ m ∈ F, (1 : ℝ) / m ≤ ∑ m ∈ freePoints n P A, (1 : ℝ) / m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [hF, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hm
      obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, hnf⟩ := hm
      unfold freePoints
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_, h2n, hcop m hr, ?_⟩
      · have : (n : ℝ) < 8 * m := by linarith
        exact_mod_cast this
      · intro a ha hdv
        by_contra hne
        exact hnf ⟨a, ha, hdv, hne⟩
    · intros; positivity
  -- non-free part
  let G : ℕ → ℕ := fun m => if h : ∃ a ∈ A', a ∣ m ∧ a < m then h.choose else 0
  have hNmem : ∀ m ∈ N, ∃ a ∈ A', a ∣ m ∧ a < m := by
    intro m hm
    rw [hN, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hm
    obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, a, ha, hdv, hne⟩ := hm
    have hm0 : 0 < m := by omega
    have hale : a ≤ m := Nat.le_of_dvd hm0 hdv
    have hlt : a < m := lt_of_le_of_ne hale hne
    refine ⟨a, ?_, hdv, hlt⟩
    rw [hA', Finset.mem_filter]
    refine ⟨ha, ?_, ?_⟩
    · -- a rough
      have hra : rough T a := fun p hp hpa => hr p hp (hpa.trans hdv)
      exact hcop a hra
    · obtain ⟨j, hj⟩ := hdv
      have ha1 := (hA1 a ha).1
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
      have hj1 : j ≠ 1 := by rintro rfl; simp at hj; omega
      obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd hj1
      have hTp : T < (p : ℝ) := hr p hp (hpj.trans ⟨a, by rw [hj]; ring⟩)
      have hpj' : p ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpj
      have hpjR : (p : ℝ) ≤ j := by exact_mod_cast hpj'
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have hmR : (2 * m : ℝ) ≤ n := by exact_mod_cast h2n
      have hmj : (m : ℝ) = a * j := by rw [hj]; push_cast; ring
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
  have hGmem : ∀ m ∈ N, G m ∈ A' ∧ G m ∣ m ∧ G m < m := by
    intro m hm
    have h := hNmem m hm
    simp only [G, dif_pos h]
    exact h.choose_spec
  have hNle : ∑ m ∈ N, (1 : ℝ) / m ≤
      ∑ a ∈ A', (1 / (a : ℝ)) * roughSum T ((n : ℝ) / (2 * a)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := N) (t := A') (g := G)
      (fun m hm => (hGmem m hm).1)]
    apply Finset.sum_le_sum
    intro a ha
    have ha' := ha
    rw [hA', Finset.mem_filter] at ha'
    obtain ⟨haA, hacop, haT⟩ := ha'
    have ha1 : 1 ≤ a := (hA1 a haA).1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
    set Ja := (Finset.Icc 2 ⌊(n : ℝ) / (2 * a)⌋₊).filter
      (fun j : ℕ => (n : ℝ) / (2 * a) < 4 * (j : ℝ) ∧ rough T j) with hJa
    have hsub : N.filter (fun m => G m = a) ⊆ Ja.image (fun j => a * j) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmN, hGa⟩ := hm
      obtain ⟨_, hdv, hlt⟩ := hGmem m hmN
      rw [hGa] at hdv hlt
      obtain ⟨j, hj⟩ := hdv
      have hmN' := hmN
      rw [hN, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hmN'
      obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, _⟩ := hmN'
      rw [Finset.mem_image]
      refine ⟨j, ?_, hj.symm⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
      have hj1 : j ≠ 1 := by rintro rfl; simp at hj; omega
      have hmR : (2 * m : ℝ) ≤ n := by exact_mod_cast h2n
      have hmj : (m : ℝ) = a * j := by rw [hj]; push_cast; ring
      rw [hJa, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (by positivity)]
      refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · intro p hp hpj
        exact hr p hp (hpj.trans ⟨a, by rw [hj]; ring⟩)
    calc ∑ m ∈ N.filter (fun m => G m = a), (1 : ℝ) / m
        ≤ ∑ m ∈ Ja.image (fun j => a * j), (1 : ℝ) / m := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intros; positivity
      _ = ∑ j ∈ Ja, (1 : ℝ) / ((a * j : ℕ) : ℝ) := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
      _ = (1 / (a : ℝ)) * roughSum T ((n : ℝ) / (2 * a)) := by
          unfold roughSum
          rw [← hJa, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          rw [one_div_mul_one_div]
  rw [hsplit]
  exact add_le_add hFle hNle

theorem w2_partition_exp (n : ℕ) (hn : 16 ≤ n) (P : ℕ) (hP : 0 < P) (t : ℝ)
    (ht : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ Real.exp t) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) (z : ℕ → ℝ) (hz : ∀ a ∈ A, z a = Real.log ((n : ℝ) / (2 * a))) :
    roughSum (Real.exp t) ((n : ℝ) / 2) ≤ (∑ m ∈ freePoints n P A, (1 : ℝ) / m) +
      ∑ a ∈ A.filter (fun a : ℕ => Nat.Coprime a P ∧ t < z a),
        (1 / (a : ℝ)) * roughSum (Real.exp t) (Real.exp (z a)) := by
  have h := w2_partition n hn P hP (Real.exp t) ht A hA1 hA2 h1
  have hpos : ∀ a ∈ A, (0 : ℝ) < (n : ℝ) / (2 * a) := by
    intro a ha
    have : (1 : ℝ) ≤ a := by exact_mod_cast (hA1 a ha).1
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hfil : A.filter (fun a : ℕ => Nat.Coprime a P ∧ Real.exp t < (n : ℝ) / (2 * a)) =
      A.filter (fun a : ℕ => Nat.Coprime a P ∧ t < z a) := by
    apply Finset.filter_congr
    intro a ha
    rw [hz a ha, ← Real.lt_log_iff_exp_lt (hpos a ha)]
  rw [hfil] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_filter] at ha
  rw [hz a ha.1, Real.exp_log (hpos a ha.1)]

end

end W2Partition

-- ===== the induction =====

/-- Right-endpoint sums of monotone sequences starting at `s` are `≤ J`. -/
def W2Sweep (f : ℝ → ℝ) (s J : ℝ) : Prop :=
  ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = s →
    ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ J

theorem w2_sweep_peel (f : ℝ → ℝ) {s r1 J : ℝ} (h : W2Sweep f s J) (hs : s ≤ r1) :
    W2Sweep f r1 (J - (r1 - s) * f r1) := by
  intro N r hr hr0
  have hmono : Monotone (fun j : ℕ => if j = 0 then s else r (j - 1)) := by
    apply monotone_nat_of_le_succ
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hr0, hs]
    · have : j ≠ 0 := by omega
      simp only [this, if_false, Nat.succ_ne_zero]
      have : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [this]
      exact hr (Nat.le_succ _)
  have := h (N + 1) _ hmono (by simp)
  rw [Finset.sum_range_succ'] at this
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_add, if_true] at this
  simp only [hr0] at this
  linarith

theorem w2_sweep_nonneg (f : ℝ → ℝ) {s J : ℝ} (h : W2Sweep f s J) : 0 ≤ J := by
  have := h 0 (fun _ => s) monotone_const rfl
  simpa using this

theorem w2_abel {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1))
    (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (m : ℝ) (hm : 0 ≤ m) (r ν : ι → ℝ) :
    ∀ (n : ℕ) (P : Finset ι), P.card = n → ∀ (s roughSum J : ℝ), 1 ≤ s → (∀ a ∈ P, s ≤ r a) →
      (∀ a ∈ P, 0 ≤ ν a) → W2Sweep f s J →
      (∀ a ∈ P, ∑ b ∈ P.filter (fun b => r b ≤ r a), ν b ≤ roughSum + m * (r a - s)) →
      ∀ a0 ∈ P, (∀ b ∈ P, r a0 ≤ r b) →
        ∑ a ∈ P, ν a * f (r a) ≤ f (r a0) * roughSum + m * J := by
  intro n
  induction n with
  | zero =>
    intro P hP s roughSum J _ _ _ _ _ a0 ha0
    simp [Finset.card_eq_zero.mp hP] at ha0
  | succ n ih =>
    intro P hP s roughSum J hs1 hsr hν hsw hF a0 ha0 hmin
    set P' := P.erase a0 with hP'
    have hcard : P'.card = n := by
      rw [hP', Finset.card_erase_of_mem ha0, hP]; rfl
    have hr0 : s ≤ r a0 := hsr a0 ha0
    set H' := roughSum + m * (r a0 - s) - ν a0 with hH'
    set J' := J - (r a0 - s) * f (r a0) with hJ'
    have hsw' : W2Sweep f (r a0) J' := w2_sweep_peel f hsw hr0
    have hJ'0 : 0 ≤ J' := w2_sweep_nonneg f hsw'
    have hf0a : 0 ≤ f (r a0) := hf0 _ (le_trans hs1 hr0)
    have hH'0 : 0 ≤ H' := by
      have h1 := hF a0 ha0
      have h2 : ν a0 ≤ ∑ b ∈ P.filter (fun b => r b ≤ r a0), ν b :=
        Finset.single_le_sum (f := ν) (fun b hb => hν b (Finset.mem_filter.mp hb).1)
          (Finset.mem_filter.mpr ⟨ha0, le_rfl⟩)
      rw [hH']; linarith
    have key : ∑ a ∈ P', ν a * f (r a) ≤ f (r a0) * H' + m * J' := by
      rcases P'.eq_empty_or_nonempty with he | hne
      · rw [he]
        simp only [Finset.sum_empty]
        have := mul_nonneg hf0a hH'0
        have := mul_nonneg hm hJ'0
        linarith
      · obtain ⟨a1, ha1, ha1min⟩ := Finset.exists_min_image P' r hne
        have ha1P : a1 ∈ P := Finset.mem_of_mem_erase ha1
        have := ih P' hcard (r a0) H' J' (le_trans hs1 hr0)
          (fun a ha => hmin a (Finset.mem_of_mem_erase ha))
          (fun a ha => hν a (Finset.mem_of_mem_erase ha)) hsw' ?_ a1 ha1 ha1min
        · have hle : f (r a1) ≤ f (r a0) :=
            hf (Set.mem_Ici.mpr (le_trans hs1 hr0))
              (Set.mem_Ici.mpr (le_trans hs1 (hsr a1 ha1P))) (hmin a1 ha1P)
          have := mul_le_mul_of_nonneg_right hle hH'0
          linarith
        · intro a ha
          have haP : a ∈ P := Finset.mem_of_mem_erase ha
          have hra : r a0 ≤ r a := hmin a haP
          have h1 := hF a haP
          have e1 : P'.filter (fun b => r b ≤ r a) = (P.filter (fun b => r b ≤ r a)).erase a0 := by
            rw [hP', Finset.filter_erase]
          have h0mem : a0 ∈ P.filter (fun b => r b ≤ r a) := Finset.mem_filter.mpr ⟨ha0, hra⟩
          have e2 := Finset.add_sum_erase _ ν h0mem
          rw [e1]
          rw [hH']
          linarith
    have e3 := Finset.add_sum_erase P (fun a => ν a * f (r a)) ha0
    rw [← e3]
    have : ν a0 * f (r a0) + (f (r a0) * H' + m * J') = f (r a0) * roughSum + m * J := by
      rw [hH', hJ']; ring
    linarith

theorem w2_induct (L : Finset ℕ) (mu : ℕ → ℝ) (hmu : ∀ a ∈ L, 0 ≤ mu a) (z : ℕ → ℝ)
    (t0 w U c I C0 : ℝ) (ht0 : 0 < t0) (htw : t0 < w) (hU : 0 ≤ U) (hc : 0 < c)
    (hI0 : 0 ≤ I) (hI1 : I < 1) (hC0 : 0 ≤ C0)
    (f R : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1)) (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hf1 : f 1 ≤ 1)
    (hR : ∀ t, 0 ≤ R t)
    (hz : ∀ a ∈ L, z a < w)
    (hI : ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ I)
    (hstart : 1 + C0 ≤ w * U / (c * (1 - I)))
    (hstep : ∀ t, t0 ≤ t → t < w →
      (1 - ∑ a ∈ L.filter (fun a => t < z a), mu a) + R t ≤
        t * U / c + ∑ a ∈ L.filter (fun a => t < z a), mu a * f (z a / t) + C0 * f (w / t)) :
    (1 - ∑ a ∈ L.filter (fun a => t0 < z a), mu a) + R t0 / 2 ≤ t0 * U / (c * (1 - I)) := by
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  have key : ∀ n : ℕ, ∀ t : ℝ, t0 ≤ t → t < w → (L.filter (fun a => t < z a)).card = n →
      (1 - ∑ a ∈ L.filter (fun a => t < z a), mu a) + R t / 2 ≤ t * U / (c * (1 - I)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t ht htw' hn
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    set Lt := L.filter (fun a => t < z a) with hLt
    set m := t * U / (c * (1 - I)) with hm
    have hm0 : 0 ≤ m := by positivity
    set S := ∑ a ∈ Lt, mu a with hS
    -- induction hypothesis for the levels above t
    have hIH : ∀ a ∈ Lt, 1 - ∑ b ∈ L.filter (fun b => z a < z b), mu b
        ≤ z a * U / (c * (1 - I)) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hsub : L.filter (fun b => z a < z b) ⊂ Lt := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, ha, by simp⟩
        · intro b hb
          have hb' := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hb'.1, lt_trans ha'.2 hb'.2⟩
      have := ih _ (hn ▸ Finset.card_lt_card hsub) (z a) (le_trans ht ha'.2.le) (hz a ha'.1) rfl
      have := hR (z a)
      linarith
    -- the data for the abstract lemma
    let P : Finset (Option ℕ) := Finset.insertNone Lt
    let r : Option ℕ → ℝ := fun o => o.elim (w / t) (fun a => z a / t)
    let ν : Option ℕ → ℝ := fun o => o.elim C0 (fun a => mu a)
    have hLtL : ∀ a ∈ Lt, a ∈ L ∧ t < z a := fun a ha => Finset.mem_filter.mp ha
    have hnone : (none : Option ℕ) ∈ P := by simp [P]
    have hPmem : ∀ a ∈ Lt, (some a : Option ℕ) ∈ P := by
      intro a ha; simp [P, ha]
    have hr1 : ∀ o ∈ P, 1 ≤ r o := by
      intro o ho
      cases o with
      | none =>
        show 1 ≤ w / t
        rw [le_div_iff₀ htpos]; linarith
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        show 1 ≤ z a / t
        rw [le_div_iff₀ htpos]; linarith [(hLtL a ha).2]
    have hν : ∀ o ∈ P, 0 ≤ ν o := by
      intro o ho
      cases o with
      | none => exact hC0
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        exact hmu a (hLtL a ha).1
    have hPsum : ∀ g : Option ℕ → ℝ, ∑ o ∈ P, g o = g none + ∑ a ∈ Lt, g (some a) := by
      intro g; exact Finset.sum_insertNone _ _
    have hmw : m * (w / t) = w * U / (c * (1 - I)) := by
      rw [hm]; field_simp
    have hF : ∀ o ∈ P, ∑ b ∈ P.filter (fun b => r b ≤ r o), ν b ≤
        (m - (1 - S)) + m * (r o - 1) := by
      intro o ho
      cases o with
      | none =>
        have h1 : ∑ b ∈ P.filter (fun b => r b ≤ r none), ν b ≤ ∑ b ∈ P, ν b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b hb _ => hν b hb)
        rw [hPsum] at h1
        have h2 : ν none = C0 := rfl
        have h3 : r none = w / t := rfl
        have h4 : ∑ a ∈ Lt, ν (some a) = S := rfl
        rw [h2, h4] at h1
        have h5 : m * (r none - 1) = m * (w / t) - m := by rw [h3]; ring
        rw [h5]
        have : m * (w / t) = w * U / (c * (1 - I)) := hmw
        linarith
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        have hat := hLtL a ha
        -- split S
        have hsplit : S = ∑ b ∈ L.filter (fun b => z a < z b), mu b +
            ∑ b ∈ L, (if t < z b ∧ z b ≤ z a then mu b else 0) := by
          rw [hS, hLt, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          by_cases h1 : t < z b <;> by_cases h2 : z a < z b <;> simp [h1, h2] <;> linarith
        have hfilt : ∑ b ∈ P.filter (fun b => r b ≤ r (some a)), ν b =
            ∑ b ∈ L, (if t < z b ∧ z b ≤ z a then mu b else 0) := by
          rw [Finset.sum_filter, hPsum]
          have hn0 : ¬ (r none ≤ r (some a)) := by
            show ¬ (w / t ≤ z a / t)
            rw [not_le]
            exact div_lt_div_of_pos_right (hz a hat.1) htpos
          rw [if_neg hn0, zero_add, hLt, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro b _
          by_cases h1 : t < z b
          · have : (r (some b) ≤ r (some a)) ↔ z b ≤ z a := by
              show z b / t ≤ z a / t ↔ _
              exact div_le_div_iff_of_pos_right htpos
            simp only [h1, if_true, this, true_and]
            rfl
          · simp [h1]
        rw [hfilt]
        have h5 := hIH a ha
        have h6 : r (some a) = z a / t := rfl
        have h7 : m * (z a / t) = z a * U / (c * (1 - I)) := by
          rw [hm]; field_simp
        rw [h6]
        have : m * (z a / t - 1) = z a * U / (c * (1 - I)) - m := by rw [mul_sub, h7]; ring
        rw [this]
        linarith
    have hsw : W2Sweep f 1 I := hI
    obtain ⟨a0, ha0, ha0min⟩ := Finset.exists_min_image P r ⟨none, hnone⟩
    have habel := w2_abel f hf hf0 m hm0 r ν _ P rfl 1 (m - (1 - S)) I le_rfl hr1 hν hsw
      (by intro o ho; have := hF o ho; linarith) a0 ha0 ha0min
    have hsumP : ∑ a ∈ P, ν a * f (r a) = C0 * f (w / t) + ∑ a ∈ Lt, mu a * f (z a / t) := by
      rw [hPsum]
      rfl
    rw [hsumP] at habel
    have hst := hstep t ht htw'
    have htU : t * U / c = (1 - I) * m := by
      rw [hm]; field_simp
    have hfa0 := hf0 _ (hr1 a0 ha0)
    have hfa1 : f (r a0) ≤ 1 :=
      le_trans (hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hr1 a0 ha0)) (hr1 a0 ha0)) hf1
    have hR0 := hR t
    set φ := f (r a0) with hφ
    set e := 1 - S with he
    have hmain : e + R t ≤ m + φ * (m - e) := by
      have : (1 - I) * m + (φ * (m - e) + m * I) = m + φ * (m - e) := by ring
      rw [htU] at hst
      linarith
    have hem : e ≤ m := by
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg hfa0 (sub_nonneg.mpr hcon.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hfa1) (sub_nonneg.mpr hem)]
  exact key _ t0 le_rfl htw rfl

-- ===== the closing theorems =====

theorem w2_rcF_nonneg (q P : ℕ) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t) (d t : ℕ) :
    0 ≤ coverSum q P W d t := by
  unfold coverSum
  exact Finset.sum_nonneg (fun j _ => div_nonneg (hW _ _) (Nat.cast_nonneg j))

namespace FreePoint
/-- `rho_t = ∏_{p ≤ e^t prime} (1 - 1/p)`. -/
noncomputable def freeMertensProduct (t : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

-- The relative excess of the rough sum over its expected value, in logarithmic variables.
/-- `D(z,t) = H_t(z)/(b rho_t) - 1`, `b = log 4`; `H_t(z) = H (exp t) (exp z)`
(`m ≥ 2`, `e^(z-b) < m ≤ e^z`, all primes of `m` `> e^t`). -/
noncomputable def excessExp (z t : ℝ) : ℝ :=
  roughSum (Real.exp t) (Real.exp z) / (Real.log 4 * freeMertensProduct t) - 1

end FreePoint
open FreePoint

-- The claim follows when the free sum alone outweighs the error terms.
/-- Small case: no windows.  `s U > eps + K/n` closes by the ledger with `L` empty. -/
theorem close_without_windows (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s eps K : ℚ)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : ∀ a ∈ A, 1 ≤ coverSum q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ coverSum q P W 1 (q * n / m))
    (hF : coverSum q P W 1 (q * n) ≤ 1 + eps + K / n)
    (hU : eps + K / n < s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  have h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n →
      1 + (-1) - 0 * a / n ≤ coverSum q P W 1 (q * n / a) := by
    intro a _ _
    have := w2_rcF_nonneg q P W hW 1 (q * n / a)
    simpa using this
  have := w2_ledger q P n hq W hW s (-1) 0 A hA1 hA2 h1 h2 h3 ∅ (Finset.empty_subset _)
    (by simp) (by simp)
  simp only [Finset.sum_empty, add_zero] at this
  linarith

-- The claim follows from the window bounds and the numeric conditions.
set_option maxHeartbeats 1000000 in
theorem close_with_windows
    (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s eps K : ℚ) (heps : 0 ≤ eps)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1A : 1 ∉ A)
    -- table facts
    (h1 : ∀ a ∈ A, 1 ≤ coverSum q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ coverSum q P W 1 (q * n / m))
    (h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n → 1 + eps - K * a / n ≤ coverSum q P W 1 (q * n / a))
    (hF : coverSum q P W 1 (q * n) ≤ 1 + eps + K / n)
    -- what P and t0 must satisfy
    (hP : 0 < P) (hP6 : 6 ∣ P) (t0 : ℝ)
    (ht0P : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ Real.exp t0) (ht4 : 4 ≤ Real.exp t0)
    -- constants
    (c I C0 kappa : ℝ) (hc : 0 < c) (hI0 : 0 ≤ I) (hI1 : I < 1) (hC0 : 0 ≤ C0)
    (hkappa : 0 ≤ kappa)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1)) (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hf1 : f 1 ≤ 1)
    (hI : ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ I)
    -- windows
    (hD : ∀ t, t0 < t → ∀ r, 1 ≤ r → excessExp (r * t) t ≤ f r)
    (hD0 : ∀ r, 1 ≤ r → excessExp (r * t0) t0 ≤ f r - kappa * Real.exp (-(t0 * (r - 1))))
    (hD2 : ∀ t, t0 ≤ t → ∀ r, 1 ≤ r → -C0 * f r ≤ excessExp (r * t + Real.log 4) t)
    (hbr : ∀ t, t0 ≤ t → c / t ≤ Real.log 4 * freeMertensProduct t)
    -- start, numbers
    (U : ℝ) (hUdef : U = ∑ m ∈ freePoints n P A, (1 : ℝ) / m)
    (hstart : 1 + C0 ≤ Real.log ((n : ℝ) / 8) * U / (c * (1 - I)))
    (hKk : (K : ℝ) ≤ kappa * eps * Real.exp t0)
    (hKU : (K : ℝ) / n < ((s : ℝ) - t0 * eps / (c * (1 - I))) * U) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  classical
  have ht0pos : 0 < t0 := by
    by_contra h
    push_neg at h
    have := Real.exp_le_one_iff.2 h
    linarith
  have hU0 : 0 ≤ U := by
    rw [hUdef]; exact Finset.sum_nonneg (fun m _ => by positivity)
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  by_cases hw : t0 < Real.log ((n : ℝ) / 8)
  · -- main case
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hw
        linarith
      · exact h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hexpw : Real.exp (Real.log ((n : ℝ) / 8)) = n / 8 := Real.exp_log (by positivity)
    have h32 : (32 : ℝ) < n := by
      have : Real.exp t0 < Real.exp (Real.log ((n : ℝ) / 8)) := Real.exp_lt_exp.2 hw
      rw [hexpw] at this
      linarith
    have hn16 : 16 ≤ n := by
      have : (16 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = Real.log ((n : ℝ) / 8) := ⟨_, rfl⟩
    rw [← hwdef] at hw hstart
    have hexpw' : Real.exp w = n / 8 := by rw [hwdef]; exact hexpw
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, ∀ a, z a = Real.log ((n : ℝ) / (2 * a)) := ⟨_, fun _ => rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : Finset ℕ, L = A.filter (fun a => Nat.Coprime a P ∧ t0 < z a) :=
      ⟨_, rfl⟩
    have hLmem : ∀ a ∈ L, a ∈ A ∧ Nat.Coprime a P ∧ t0 < z a := by
      intro a ha
      rw [hL, Finset.mem_filter] at ha
      exact ha
    have hLA : L ⊆ A := fun a ha => (hLmem a ha).1
    have hLP : ∀ a ∈ L, Nat.Coprime a P := fun a ha => (hLmem a ha).2.1
    have hapos : ∀ a ∈ A, (0 : ℝ) < a := by
      intro a ha
      have := (hA1 a ha).1
      exact_mod_cast (by omega : 0 < a)
    have hexpz : ∀ a ∈ A, Real.exp (z a) = n / (2 * a) := by
      intro a ha
      have := hapos a ha
      rw [hz a]
      exact Real.exp_log (by positivity)
    have ha4 : ∀ a ∈ L, 4 < a := by
      intro a ha
      obtain ⟨haA, hcop, _⟩ := hLmem a ha
      have ha1 := (hA1 a haA).1
      have hne : a ≠ 1 := fun h => h1A (h ▸ haA)
      by_contra hcon
      push_neg at hcon
      have h2P : 2 ∣ P := dvd_trans (by norm_num) hP6
      have h3P : 3 ∣ P := dvd_trans (by norm_num) hP6
      have hg := hcop.gcd_eq_one
      have : a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl
      · have := Nat.dvd_gcd (dvd_refl 2) h2P; rw [hg] at this; omega
      · have := Nat.dvd_gcd (dvd_refl 3) h3P; rw [hg] at this; omega
      · have := Nat.dvd_gcd (by norm_num : 2 ∣ 4) h2P; rw [hg] at this; omega
    have hL8 : ∀ a ∈ L, 8 * a ≤ n := by
      intro a ha
      obtain ⟨haA, _, hlt⟩ := hLmem a ha
      have hp := hapos a haA
      have h := Real.exp_lt_exp.2 hlt
      rw [hexpz a haA] at h
      have h' : 4 < (n : ℝ) / (2 * a) := lt_of_le_of_lt ht4 h
      rw [lt_div_iff₀ (by positivity)] at h'
      have : (8 * a : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hzw : ∀ a ∈ L, z a < w := by
      intro a ha
      have hp := hapos a (hLA ha)
      have h4 : (4 : ℝ) < a := by exact_mod_cast ha4 a ha
      rw [hz a, hwdef]
      apply Real.log_lt_log (by positivity)
      exact div_lt_div_of_pos_left hnR (by norm_num) (by linarith)
    -- the correction term
    obtain ⟨R, hRdef⟩ : ∃ R : ℝ → ℝ, ∀ t, R t =
        if t = t0 then kappa * ∑ a ∈ L, (1 / (a : ℝ)) * Real.exp (-(z a - t0)) else 0 :=
      ⟨_, fun _ => rfl⟩
    have hR : ∀ t, 0 ≤ R t := by
      intro t
      rw [hRdef]
      split_ifs
      · exact mul_nonneg hkappa (Finset.sum_nonneg (fun a _ => by positivity))
      · exact le_rfl
    -- the window for members
    have hDa : ∀ a ∈ L, ∀ t, t0 ≤ t → t < z a →
        excessExp (z a) t ≤ f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0) := by
      intro a ha t ht hlt
      have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
      have hr : 1 ≤ z a / t := (one_le_div htpos).2 hlt.le
      have hzt : z a / t * t = z a := div_mul_cancel₀ _ htpos.ne'
      rcases eq_or_lt_of_le ht with h | h
      · subst h
        have := hD0 (z a / t0) hr
        rw [hzt] at this
        have e : -(t0 * (z a / t0 - 1)) = -(z a - t0) := by field_simp
        rw [e] at this
        simpa using this
      · have := hD t h (z a / t) hr
        rw [hzt] at this
        rw [if_neg (ne_of_gt h)]
        linarith
    have hstep : ∀ t, t0 ≤ t → t < w →
        (1 - ∑ a ∈ L.filter (fun a => t < z a), (fun a : ℕ => 1 / (a : ℝ)) a) + R t ≤
          t * U / c + ∑ a ∈ L.filter (fun a => t < z a),
            (fun a : ℕ => 1 / (a : ℝ)) a * f (z a / t) + C0 * f (w / t) := by
      intro t ht htw
      have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.log 4 * freeMertensProduct t := ⟨_, rfl⟩
      have hB' : c / t ≤ B := hB ▸ hbr t ht
      have hBpos : 0 < B := lt_of_lt_of_le (div_pos hc htpos) hB'
      have hBt : c ≤ B * t := (div_le_iff₀ htpos).1 hB'
      have hpart := w2_partition_exp n hn16 P hP t
        (fun p hp hpP => le_trans (ht0P p hp hpP) (Real.exp_le_exp.2 ht)) A hA1 hA2 h1A z
        (fun a _ => hz a)
      have hfil : A.filter (fun a => Nat.Coprime a P ∧ t < z a) = L.filter (fun a => t < z a) := by
        ext a
        rw [hL]
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hc', hlt⟩
          exact ⟨⟨ha, hc', lt_of_le_of_lt ht hlt⟩, hlt⟩
        · rintro ⟨⟨ha, hc', _⟩, hlt⟩
          exact ⟨ha, hc', hlt⟩
      rw [hfil, ← hUdef] at hpart
      -- lower bound for the left side
      have hn2 : (n : ℝ) / 2 = Real.exp (w + Real.log 4) := by
        rw [Real.exp_add, hexpw', Real.exp_log (by norm_num)]
        ring
      have hr1 : 1 ≤ w / t := (one_le_div htpos).2 htw.le
      have hD2' := hD2 t ht (w / t) hr1
      rw [div_mul_cancel₀ _ htpos.ne'] at hD2'
      unfold excessExp at hD2'
      rw [← hB] at hD2'
      have hHlow : (1 - C0 * f (w / t)) * B ≤ roughSum (Real.exp t) ((n : ℝ) / 2) := by
        rw [hn2]
        exact (le_div_iff₀ hBpos).1 (by linarith)
      -- upper bound for each member
      have hmem : ∀ a ∈ L.filter (fun a => t < z a),
          (1 / (a : ℝ)) * roughSum (Real.exp t) (Real.exp (z a)) ≤
            B * ((1 / (a : ℝ)) * (1 + f (z a / t) -
              (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0))) := by
        intro a ha
        obtain ⟨haL, hlt⟩ := Finset.mem_filter.1 ha
        have hp := hapos a (hLA haL)
        have h := hDa a haL t ht hlt
        unfold excessExp at h
        rw [← hB] at h
        have h' : roughSum (Real.exp t) (Real.exp (z a)) ≤
            (1 + f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) * B :=
          (div_le_iff₀ hBpos).1 (by linarith)
        have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
        calc (1 / (a : ℝ)) * roughSum (Real.exp t) (Real.exp (z a))
            ≤ (1 / (a : ℝ)) * ((1 + f (z a / t) -
              (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) * B) :=
              mul_le_mul_of_nonneg_left h' this
          _ = _ := by ring
      have hsum := Finset.sum_le_sum hmem
      rw [← Finset.mul_sum] at hsum
      have hRsum : ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) *
          (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0) = R t := by
        rw [hRdef]
        by_cases h : t = t0
        · subst h
          rw [Finset.filter_true_of_mem (fun a ha => (hLmem a ha).2.2)]
          simp only [if_true]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        · simp [h]
      have hexp : ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) *
          (1 + f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) =
          ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) +
          ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) * f (z a / t) - R t := by
        rw [← hRsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hexp] at hsum
      have hUB : U ≤ B * (t * U / c) := by
        have : B * (t * U / c) - U = U * (B * t - c) / c := by field_simp
        have h0 : 0 ≤ U * (B * t - c) / c :=
          div_nonneg (mul_nonneg hU0 (by linarith)) hc.le
        linarith
      simp only []
      set S1 := ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) with hS1
      set S2 := ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) * f (z a / t) with hS2
      have hBY : B * ((1 - S1) + R t - (t * U / c + S2 + C0 * f (w / t))) ≤ 0 := by
        nlinarith
      by_contra hcon
      push_neg at hcon
      have := mul_pos hBpos (sub_pos.2 hcon)
      linarith
    have hind := w2_induct L (fun a : ℕ => 1 / (a : ℝ)) (fun a _ => by positivity) z t0 w U c I C0
      ht0pos hw hU0 hc hI0 hI1 hC0 f R hf hf0 hf1 hR hzw hI hstart hstep
    have hfilL : L.filter (fun a => t0 < z a) = L :=
      Finset.filter_true_of_mem (fun a ha => (hLmem a ha).2.2)
    rw [hfilL] at hind
    try simp only [] at hind
    have hRval : R t0 = 2 * kappa * Real.exp t0 * L.card / n := by
      rw [hRdef, if_pos rfl, Finset.mul_sum]
      have key : ∀ a ∈ L, kappa * ((1 / (a : ℝ)) * Real.exp (-(z a - t0))) =
          kappa * Real.exp t0 * 2 / n := by
        intro a ha
        have hp := hapos a (hLA ha)
        have e : Real.exp (-(z a - t0)) = Real.exp t0 * (2 * a / n) := by
          rw [show -(z a - t0) = t0 + -(z a) by ring, Real.exp_add, Real.exp_neg,
            hexpz a (hLA ha)]
          field_simp
        rw [e]
        field_simp
      rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
      ring
    -- the ledger
    have hled := w2_ledger q P n hq W hW s eps K A hA1 hA2 h1 h2 h3 L hLA hLP hL8
    have hled' : ((∑ a ∈ A, (1 : ℚ) / a + s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m +
        ∑ a ∈ L, (1 / (a : ℚ)) * (eps - K * a / n) : ℚ) : ℝ) ≤ ((1 + eps + K / n : ℚ) : ℝ) :=
      Rat.cast_le.2 (hled.trans hF)
    push_cast at hled'
    rw [← hUdef] at hled'
    have hLsum : ∑ a ∈ L, (1 / (a : ℝ)) * ((eps : ℝ) - (K : ℝ) * a / n) =
        eps * ∑ a ∈ L, (1 / (a : ℝ)) - K * L.card / n := by
      have key : ∀ a ∈ L, (1 / (a : ℝ)) * ((eps : ℝ) - (K : ℝ) * a / n) =
          eps * (1 / (a : ℝ)) - K / n := by
        intro a ha
        have hp := hapos a (hLA ha)
        field_simp
      rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hLsum] at hled'
    -- arithmetic
    have e1 : ((s : ℝ) - t0 * eps / (c * (1 - I))) * U =
        s * U - eps * (t0 * U / (c * (1 - I))) := by ring
    rw [e1] at hKU
    have hcard : (0 : ℝ) ≤ L.card / n := by positivity
    have h4 : (eps : ℝ) * ((1 - ∑ a ∈ L, 1 / (a : ℝ)) + R t0 / 2) ≤
        eps * (t0 * U / (c * (1 - I))) :=
      mul_le_mul_of_nonneg_left hind (by exact_mod_cast heps)
    have h5 : (K : ℝ) * (L.card / n) ≤ kappa * eps * Real.exp t0 * (L.card / n) :=
      mul_le_mul_of_nonneg_right hKk hcard
    rw [hRval] at h4
    have h6 : (eps : ℝ) * (2 * kappa * Real.exp t0 * L.card / n / 2) =
        kappa * eps * Real.exp t0 * (L.card / n) := by ring
    have h7 : (K : ℝ) * L.card / n = K * (L.card / n) := by ring
    rw [h7] at hled'
    linarith
  · push_neg at hw
    have hY : 1 ≤ t0 * U / (c * (1 - I)) := by
      have h2 : Real.log ((n : ℝ) / 8) * U / (c * (1 - I)) ≤ t0 * U / (c * (1 - I)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hU0) hcI.le
      linarith
    have hUq : eps + K / n < s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m := by
      have : ((eps + K / n : ℚ) : ℝ) < ((s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m : ℚ) : ℝ) := by
        push_cast
        rw [← hUdef]
        have e1 : ((s : ℝ) - t0 * eps / (c * (1 - I))) * U =
            s * U - eps * (t0 * U / (c * (1 - I))) := by ring
        rw [e1] at hKU
        have : (eps : ℝ) ≤ eps * (t0 * U / (c * (1 - I))) :=
          le_mul_of_one_le_right (by exact_mod_cast heps) hY
        linarith
      exact_mod_cast this
    have := close_without_windows q P n hq W hW s eps K A hA1 hA2 h1 h2 hF hUq
    have h' : ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.2 this
    push_cast at h'
    exact h'
end

section -- TableClosingBounds
-- The facts about table 4b that the closing step needs.

/-!
The finite checks and the window bounds of table 4b that the closing theorem of the large range asks for.
-/

namespace TableClosing

def t4b_W1_aux : ∀ t, 12 ≤ t → t ≤ 47 → (22:ℚ)/1000 ≤ tableWeight 1 t := by
  decide +kernel

def t4b_F1_aux : ∀ t, 12 ≤ t → t ≤ 47 → 1 + (22:ℚ)/1000 ≤ coverSum 6 420 tableWeight 1 t := by
  decide +kernel

/-- the range: `n < 8 m`, `2 m <= n` give `12 <= 6 n / m <= 47` -/
theorem t4b_range (n m : ℕ) (h8 : n < 8 * m) (h2 : 2 * m ≤ n) :
    12 ≤ 6 * n / m ∧ 6 * n / m ≤ 47 := by
  have hm : 0 < m := by omega
  constructor
  · exact (Nat.le_div_iff_mul_le hm).2 (by omega)
  · have : 6 * n / m < 48 := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
    omega

-- Kernels on `table_window_excess` (uses the finite checks `t4b_W1_aux` and `t4b_F1_aux`) with all it uses (export of 13 MB),
-- each run alone, 6 GB VM:
--   kernel        seconds   peak MiB   answer
--   con-ron             4        107   yes      (--verified --jobs=1)
--   nanoda              2         18   yes
--   leanchecker         3         77   yes
--   lean4lean     not run
-- On the prime window the weights and sums of table 4b exceed their targets by 22 thousandths.
/-- hypothesis `h2` of close_without_windows / close_with_windows (q = 6, P = 420, W = tableWeight, s = 22/1000) -/
theorem table_window_excess (n : ℕ) : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m 420 →
    (22:ℚ)/1000 ≤ tableWeight 1 (6 * n / m) ∧ 1 + (22:ℚ)/1000 ≤ coverSum 6 420 tableWeight 1 (6 * n / m) := by
  intro m h8 h2 _
  obtain ⟨hlo, hhi⟩ := t4b_range n m h8 h2
  exact ⟨t4b_W1_aux _ hlo hhi, t4b_F1_aux _ hlo hhi⟩

-- The prime window gives a lower bound for the reciprocal sum of the free points.
/-- (a) The prime window gives a lower bound for `U`. -/
theorem free_sum_ge (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 64 ≤ n) (k : ℝ)
    (hwin : k / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter (fun q => q.Prime), (1 : ℝ) / q) :
    k / Real.log n ≤ ∑ m ∈ freePoints n P A, (1 : ℝ) / m := by
  refine le_trans hwin (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity))
  intro q hq
  rw [Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨hlo, hhi⟩, hqp⟩ := hq
  have h8 : n < 8 * q := by omega
  have h2 : 2 * q ≤ n := by omega
  have h7 : 7 < q := by omega
  refine prime_mem_freePoints n P A h1 q hqp h8 h2 (fun hd => ?_)
  have := hP7 q hqp hd
  omega

-- The first numeric condition of the closing step.
/-- (b) The hypothesis `hstart` of `close_with_windows`. -/
theorem close_start_bound (n : ℕ) (n0 U k c I C0 : ℝ) (hn0 : 8 < n0) (hn : n0 ≤ n)
    (hU : k / Real.log n ≤ U) (hk : 0 < k) (hc : 0 < c) (hI1 : I < 1)
    (hnum : (1 + C0) * (c * (1 - I)) ≤ k * (1 - Real.log 8 / Real.log n0)) :
    1 + C0 ≤ Real.log ((n : ℝ) / 8) * U / (c * (1 - I)) := by
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  have hnR : (8 : ℝ) < n := lt_of_lt_of_le hn0 hn
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl0 : 0 < Real.log n0 := Real.log_pos (by linarith)
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hmono : Real.log n0 ≤ Real.log n := Real.log_le_log (by linarith) hn
  have h8n : Real.log 8 ≤ Real.log n := Real.log_le_log (by norm_num) hnR.le
  rw [le_div_iff₀ hcI, Real.log_div (by linarith) (by norm_num)]
  refine le_trans hnum ?_
  have h1 : k * (1 - Real.log 8 / Real.log n0) ≤ k * (1 - Real.log 8 / Real.log n) := by
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have := div_le_div_of_nonneg_left hl8.le hl0 hmono
    linarith
  have h2 : k * (1 - Real.log 8 / Real.log n) =
      (Real.log n - Real.log 8) * (k / Real.log n) := by
    field_simp
  have h3 : (Real.log n - Real.log 8) * (k / Real.log n) ≤ (Real.log n - Real.log 8) * U :=
    mul_le_mul_of_nonneg_left hU (by linarith)
  linarith

/-- `log x / x` is antitone from `3` on. -/
theorem w2_log_div_le (x y : ℝ) (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9
    linarith
  exact Real.log_div_self_antitoneOn he (le_trans he hxy) hxy

/-- (c), with a general `δ`. -/
theorem w2_hKU_delta (n : ℕ) (n0 U k K δ : ℝ) (hn0 : 3 ≤ n0) (hn : n0 ≤ n)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hU : k / Real.log n ≤ U)
    (hnum : K * Real.log n0 < δ * k * n0) :
    K / n < δ * U := by
  have hnR : (3 : ℝ) ≤ n := le_trans hn0 hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0pos : (0 : ℝ) < n0 := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have h1 : K * (Real.log n / n) ≤ K * (Real.log n0 / n0) :=
    mul_le_mul_of_nonneg_left (w2_log_div_le n0 n hn0 hn) hK
  have h2 : K * (Real.log n0 / n0) < δ * k := by
    rw [← mul_div_assoc, div_lt_iff₀ hn0pos]
    exact hnum
  have h3 : K / n < δ * (k / Real.log n) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    have : K / n * Real.log n = K * (Real.log n / n) := by ring
    linarith
  exact lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left hU hδ.le)

-- The condition of the closing step that compares the error term with the free sum.
/-- (c) The hypothesis `hKU` of `close_with_windows`. -/
theorem close_error_bound (n : ℕ) (s eps K : ℚ) (n0 U k t0 c I : ℝ) (hn0 : 3 ≤ n0) (hn : n0 ≤ n)
    (hK : (0 : ℝ) ≤ K) (hδ : 0 < (s : ℝ) - t0 * eps / (c * (1 - I)))
    (hU : k / Real.log n ≤ U)
    (hnum : (K : ℝ) * Real.log n0 < ((s : ℝ) - t0 * eps / (c * (1 - I))) * k * n0) :
    (K : ℝ) / n < ((s : ℝ) - t0 * eps / (c * (1 - I))) * U :=
  w2_hKU_delta n n0 U k K _ hn0 hn hK hδ hU hnum

-- The condition of the closing step in the small case without windows.
/-- (d) The hypothesis `hU` of `close_without_windows`. -/
theorem close_small_bound (n P : ℕ) (A : Finset ℕ) (s eps K : ℚ) (n0 N1 k : ℝ)
    (hn0 : 3 ≤ n0) (hn : n0 ≤ n) (hN1 : (n : ℝ) ≤ N1)
    (heps : (0 : ℝ) ≤ eps) (hK : (0 : ℝ) ≤ K) (hk : 0 < k)
    (hU : k / Real.log n ≤ ∑ m ∈ freePoints n P A, (1 : ℝ) / m)
    (hnum : (eps : ℝ) * Real.log N1 + K * Real.log n0 / n0 < s * k) :
    eps + K / n < s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m := by
  have hnR : (3 : ℝ) ≤ n := le_trans hn0 hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hlN : Real.log n ≤ Real.log N1 := Real.log_le_log hnpos hN1
  have hl0 : 0 ≤ Real.log n0 := Real.log_nonneg (by linarith)
  have h1 : (eps : ℝ) * Real.log n ≤ eps * Real.log N1 := mul_le_mul_of_nonneg_left hlN heps
  have h2 : (K : ℝ) * (Real.log n / n) ≤ K * (Real.log n0 / n0) :=
    mul_le_mul_of_nonneg_left (w2_log_div_le n0 n hn0 hn) hK
  have e0 : (K : ℝ) * Real.log n0 / n0 = K * (Real.log n0 / n0) := by ring
  have hsk : 0 < (s : ℝ) * k := by
    have h3 : 0 ≤ (eps : ℝ) * Real.log N1 := mul_nonneg heps (le_trans hl.le hlN)
    have h4 : 0 ≤ (K : ℝ) * Real.log n0 / n0 :=
      div_nonneg (mul_nonneg hK hl0) (by linarith)
    linarith
  have hs : 0 < (s : ℝ) := pos_of_mul_pos_left hsk hk.le
  have h5 : (eps : ℝ) + K / n < s * (k / Real.log n) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    have : ((eps : ℝ) + K / n) * Real.log n = eps * Real.log n + K * (Real.log n / n) := by ring
    linarith
  have h6 : (eps : ℝ) + K / n < s * ∑ m ∈ freePoints n P A, (1 : ℝ) / m :=
    lt_of_lt_of_le h5 (mul_le_mul_of_nonneg_left hU hs.le)
  have h7 : ((eps + K / n : ℚ) : ℝ) < ((s * ∑ m ∈ freePoints n P A, (1 : ℚ) / m : ℚ) : ℝ) := by
    push_cast
    exact h6
  exact Rat.cast_lt.1 h7

-- Every prime that divides 420 is at most 7.
theorem primes_of_420_le_seven : ∀ p : ℕ, p.Prime → p ∣ 420 → p ≤ 7 := by
  intro p hp hd
  have h : p ∣ 2 * 2 * 3 * 5 * 7 := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
      · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)

end TableClosing
end

section -- MidRangeClaim
-- The claim for every n from 298 to 2^96.

/-!
The claim for `298 ≤ n ≤ 2^96`, proved with table 4b. For a set `A` without `1` the closing theorem
`close_without_windows` needs an upper bound `F_1(6n) ≤ 1 + eps + K / n` and the fact that this excess is
below `22/1000` times the sum of `1 / m` over the free `m`; the free `m` contain the primes in
`(n/8, n/2]`. The bound for `F_1(6n)` comes from the joint scan up to `n = 90000`, from the windows
up to `n = 2000000`, and from the sharp tail above that. Above `90000` the free sum is at least
`.99 / log n` (`prime_reciprocal_sum_window`).
-/

open ExactScan TableClosing

namespace MidRange

/-- If `F_1(6n)` exceeds `1` by at most `eps + K / n`, and the free points outweigh this excess,
then the sum of `1 / a` is below `1`. It reduces each range of `n` to these two bounds. -/
theorem sum_below_one_of_excess (n : ℕ) (A : Finset ℕ) (hA : ValidSet n A) (h1A : 1 ∉ A)
    (eps K : ℚ) (hF : coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + eps + K / n)
    (hU : eps + K / n < 22 / 1000 * ∑ m ∈ freePoints n 420 A, (1 : ℚ) / m) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  refine close_without_windows 6 420 n (by norm_num) tableWeight tableWeight_nonneg (22 / 1000) eps K A hA.1 hA.2 ?_
    (table_window_excess n) hF hU
  intro a ha
  obtain ⟨ha1, han⟩ := hA.1 a ha
  have h6 : 6 ≤ 6 * n / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  by_cases hg : Nat.gcd a 420 = 1
  · rw [hg]
    by_cases ht : 6 * n / a ≤ 40300000
    · exact small_join_all _ h6 ht
    · exact first_sum_ge_one _ (by omega)
  · exact ExactScan.divisors_covered _ (Nat.gcd_dvd_right _ _) hg _ h6

/-- `log x ≤ 0.6931471808 * j` when `x ≤ 2 ^ j`. -/
theorem log_le_of_le_two_pow (x : ℝ) (j : ℕ) (hx : 0 < x) (h : x ≤ 2 ^ j) :
    Real.log x ≤ j * 0.6931471808 := by
  have h1 := Real.log_le_log hx h
  rw [Real.log_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans_eq (by norm_num))
    (Nat.cast_nonneg j))

/-- One numerical check `hnum` shows that the free points outweigh the excess `eps + K / n`
for every `n ≥ 90001` from `n0 ≤ 2 ^ i` up to `2 ^ j`: their sum is at least `.99 / log n`. -/
theorem excess_below_free_sum (n : ℕ) (A : Finset ℕ) (h1A : 1 ∉ A) (hbig : 90001 ≤ n)
    (eps K : ℚ) (n0 : ℝ) (i j : ℕ)
    (hn0 : 3 ≤ n0) (hn : n0 ≤ n) (hN : (n : ℝ) ≤ 2 ^ j) (hi : n0 ≤ 2 ^ i)
    (heps : (0 : ℝ) ≤ eps) (hK : (0 : ℝ) ≤ K)
    (hnum : (eps : ℝ) * (j * 0.6931471808) + K * (i * 0.6931471808) / n0 < 22 / 1000 * (99 / 100)) :
    eps + K / n < 22 / 1000 * ∑ m ∈ freePoints n 420 A, (1 : ℚ) / m := by
  have hU : (99 / 100 : ℝ) / Real.log n ≤ ∑ m ∈ freePoints n 420 A, (1 : ℝ) / m :=
    free_sum_ge n 420 A h1A primes_of_420_le_seven (by omega) _ (prime_reciprocal_sum_window n hbig)
  refine close_small_bound n 420 A (22 / 1000) eps K n0 (2 ^ j) (99 / 100) hn0 hn hN heps hK (by norm_num) hU ?_
  refine lt_of_le_of_lt (add_le_add ?_ ?_) (hnum.trans_eq (by push_cast; rfl))
  · exact mul_le_mul_of_nonneg_left (log_le_of_le_two_pow _ j (by positivity) le_rfl) heps
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_of_le_two_pow n0 i (by linarith) hi) hK) (by linarith)

/-- The sharp tail of `F_1` gives the excess `2825 / 10^7 + 2078 / n` from `n = 2000000` on. -/
theorem first_term_tail_bound (n : ℕ) (hn : 2000000 ≤ n) :
    coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + 2825 / 10 ^ 7 + 2078 / n := by
  obtain ⟨L, -, hL, hF⟩ := SharpTable.sharp_table_bound
  have roughSum := abs_le.1 (hF (6 * n) (by omega))
  have hnR : (2000000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show ((6 * n : ℕ) : ℝ) = 6 * n by push_cast; ring] at roughSum
  have h1 : (18600000000 : ℝ) / (6 * n) ^ 2 ≤ 259 / n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg (α := ℝ) n)]
  have h2 : (10912 : ℝ) / (6 * n) + 259 / n ≤ 2078 / n := by
    rw [show (10912 : ℝ) / (6 * n) = 10912 / 6 / n by ring, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h3 : ((coverSum 6 420 tableWeight 1 (6 * n) : ℚ) : ℝ) ≤ ((1 + 2825 / 10 ^ 7 + 2078 / n : ℚ) : ℝ) := by
    push_cast
    linarith [roughSum.2]
  exact_mod_cast h3

/-- For `298 ≤ n ≤ 2^96` and a set without `1` the sum of `1 / a` is below `1`. -/
theorem mid_range_sum_below_one (n : ℕ) (hlo : 298 ≤ n) (hhi : n ≤ 2 ^ 96) (A : Finset ℕ)
    (hA : ValidSet n A) (h1A : 1 ∉ A) : ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  rcases le_or_gt n 90000 with c1 | c1
  · refine sum_below_one_of_excess n A hA h1A (MidScan.midExcess n / 10 ^ 4) 0
      (by simpa using JointScan.first_sum_middle_bound n hlo c1) ?_
    have e : MidScan.midExcess n = MidPrimeSums.midExcess n := rfl
    rw [zero_div, add_zero, e]
    refine (MidPrimeSums.mid_prime_sums n hlo c1).trans_le
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨h8, h2⟩, hqp⟩ := hq
    refine prime_mem_freePoints n 420 A h1A q hqp (by omega) (by omega) (fun hd => ?_)
    have := primes_of_420_le_seven q hqp hd
    omega
  have c1R : (90001 : ℝ) ≤ n := by exact_mod_cast c1
  rcases le_or_gt n 2000000 with c2 | c2
  · have hF : coverSum 6 420 tableWeight 1 (6 * n) ≤ 1 + 13 / 10000 + 0 / n := by
      have := first_sum_cap (6 * n) (by omega) (by omega)
      rw [zero_div]
      linarith
    refine sum_below_one_of_excess n A hA h1A _ _ hF ?_
    have c2R : (n : ℝ) ≤ 2000000 := by exact_mod_cast c2
    exact excess_below_free_sum n A h1A c1 _ _ 90001 17 21 (by norm_num) c1R
      (c2R.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2R : (2000000 : ℝ) ≤ n := by exact_mod_cast c2.le
  refine sum_below_one_of_excess n A hA h1A _ _ (first_term_tail_bound n c2.le) ?_
  rcases le_or_gt n (2 ^ 24) with c3 | c3
  · have c3R : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast c3
    exact excess_below_free_sum n A h1A c1 _ _ 2000000 21 24 (by norm_num) c2R c3R
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have c3R : (2 ^ 24 : ℝ) ≤ n := by exact_mod_cast c3.le
    have hhiR : (n : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hhi
    exact excess_below_free_sum n A h1A c1 _ _ (2 ^ 24) 24 96 (by norm_num) c3R hhiR
      le_rfl (by norm_num) (by norm_num) (by norm_num)

end MidRange

-- The claim for every n from 298 to 2^96, the middle range of the whole proof.
/-- The claim for every `n` with `298 ≤ n ≤ 2^96`, the middle range of the whole proof. -/
theorem mid_range_claim : ∀ (n : ℕ) (A : Finset ℕ), 298 ≤ n → n ≤ 2 ^ 96 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hlo hhi h1 h2 hsum
  refine absurd hsum (not_lt.2 ?_)
  by_cases h1A : 1 ∈ A
  · exact claimAt_of_one_mem ⟨h1, h2⟩ h1A
  · exact (MidRange.mid_range_sum_below_one n hlo hhi A ⟨h1, h2⟩ h1A).le
end

section -- WindowFrame
-- The shared base of the window bounds: bounds of the theta function, sums over prime windows and rough sums.
-- The step from psi to theta follows `theta_interval` of `PrimeBounds.lean`, project lefttosolve2/open-math-agents
-- (licence Apache-2.0).

/-!
The shared base of the window bounds: the bounds of the theta function, the window lemmas over prime ranges
and the step lemmas.  Below, the two premises of the steps are proved from the bounds of the psi function.
-/

namespace WindowStep

-- The exponential of 20 is at least 485000000.
theorem exp20_ge : (485000000 : ℝ) ≤ Real.exp 20 := by
  have h : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (485000000 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 20 := by norm_num
    _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h 20

end WindowStep

/-! The theta function from the psi function. -/
namespace ThetaSharp

-- The logarithmic error of the sharp psi bounds is small from the exponential of 20 on.
theorem log_error_le {x : ℝ} (hx : Real.exp 20 ≤ x) : 1103 * (1 + Real.log x) ≤ 48 / 1000000 * x := by
  have h0 := WindowStep.exp20_ge
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 (Real.exp_pos 20))
  rw [Real.log_div hx0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have h1 : x / Real.exp 20 ≤ x / 485000000 := div_le_div_of_nonneg_left hx0.le (by norm_num) h0
  linarith

-- An upper bound for the theta function from the exponential of 20 on.
theorem theta_upper_twenty : ∀ x : ℝ, Real.exp 20 ≤ x → Chebyshev.theta x ≤ (1 + (10611/1000000)) * x := by
  intro x hx
  have h0 := WindowStep.exp20_ge
  linarith [Chebyshev.theta_le_psi x, PrimeFacts.psi_sharp_upper (x := x) (by linarith), log_error_le hx]

-- A lower bound for the theta function from the exponential of 20 on.
theorem theta_lower_twenty : ∀ x : ℝ, Real.exp 20 ≤ x → (989661 / 1000000) * x ≤ Chebyshev.theta x := by
  intro x hx
  have h0 : (485000000 : ℝ) ≤ x := WindowStep.exp20_ge.trans hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h6 : (20 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num)]
    norm_num; linarith
  have h3 : x ^ (3 : ℝ)⁻¹ * 20 ≤ x ^ (2 : ℝ)⁻¹ := by
    have e : x ^ (2 : ℝ)⁻¹ = x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hx0 _)
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : x ^ (2 : ℝ)⁻¹ * 22000 ≤ x := by
    rw [inv_eq_one_div, ← Real.sqrt_eq_rpow]
    have : 22000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt hx0]
  have p (a : ℝ) := PrimeFacts.psi_coarse_upper (Real.rpow_nonneg hx0 a)
  linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x, p (2 : ℝ)⁻¹, p (3 : ℝ)⁻¹, p (5 : ℝ)⁻¹,
    PrimeFacts.psi_sharp_lower (x := x) (by linarith), log_error_le hx]

end ThetaSharp

open Finset Chebyshev

namespace PrimeWindow

-- The primes above x and at most y.
/-- the primes `x < p ≤ y` -/
noncomputable def primesIn (x y : ℝ) : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

-- A member of that window is a prime above x and at most y.
theorem mem_primesIn {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p ∈ primesIn x y) :
    x < p ∧ (p : ℝ) ≤ y ∧ p.Prime := by
  unfold primesIn at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨(Nat.floor_lt hx).1 h1, ?_, h3⟩
  have hy : 0 ≤ y := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.1 h).le] at h2
    omega
  exact (Nat.le_floor_iff hy).1 h2

open Chebyshev

/-- Abel summation over the primes of `(x, y]` with a smooth weight `F`. -/
theorem wh_abel {x y : ℝ} (F F' : ℝ → ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hF : ∀ u ∈ Set.Icc x y, HasDerivAt F (F' u) u)
    (hF'c : ContinuousOn F' (Set.Icc x y)) :
    ∑ p ∈ primesIn x y, Real.log p * F p =
      F y * θ y - F x * θ x - ∫ u in x..y, F' u * θ u := by
  have h := sum_mul_eq_sub_sub_integral_mul (fun k => if k.Prime then Real.log k else 0) hx.le hxy
    (fun t ht => (hF t ht).differentiableAt)
    ((hF'c.integrableOn_Icc).congr_fun (fun t ht => ((hF t ht).deriv).symm) measurableSet_Icc)
  have hθ : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then Real.log k else 0) = θ t := fun t => by
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  rw [primesIn, Finset.sum_filter, intervalIntegral.integral_of_le hxy]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h.trans ?_)
  · split <;> simp [mul_comm]
  · simp only [hθ]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [(hF t ⟨ht.1.le, ht.2⟩).deriv]

-- Both bounds for a weighted sum over the primes of a window when the weight falls.
/-- Both bounds for `∑ log p * F p` when the weight `F ≥ 0` falls, `G' = F` and `A1 u ≤ θ u ≤ A2 u`.
Every sum over primes of the windows is a case of it. -/
theorem weighted_prime_sum_bounds {x y A1 A2 : ℝ} (F F' G : ℝ → ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hF : ∀ u ∈ Set.Icc x y, HasDerivAt F (F' u) u)
    (hF'c : ContinuousOn F' (Set.Icc x y))
    (hG : ∀ u ∈ Set.Icc x y, HasDerivAt G (F u) u)
    (hF0 : ∀ u ∈ Set.Icc x y, 0 ≤ F u) (hF'0 : ∀ u ∈ Set.Icc x y, F' u ≤ 0)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ primesIn x y, Real.log p * F p ≤ (A2 - A1) * (x * F x) + A2 * (G y - G x) ∧
    A1 * (G y - G x) - (A2 - A1) * (x * F x) ≤ ∑ p ∈ primesIn x y, Real.log p * F p := by
  rw [wh_abel F F' hx hxy hF hF'c]
  rw [← Set.uIcc_of_le hxy] at hF'c
  have h1 : IntervalIntegrable (fun u => F' u * θ u) MeasureTheory.volume x y :=
    theta_mono.intervalIntegrable.continuousOn_mul hF'c
  have h2 : IntervalIntegrable (fun u => F' u * u) MeasureTheory.volume x y :=
    (hF'c.mul continuousOn_id).intervalIntegrable
  have hQ : ∫ u in x..y, F' u * u = (y * F y - x * F x) - (G y - G x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u * F u - G u) (fun u hu => ?_) h2]
    · ring
    · rw [Set.uIcc_of_le hxy] at hu
      exact (((hasDerivAt_id' u).mul (hF u hu)).sub (hG u hu)).congr_deriv (by ring)
  have hlo : ∫ u in x..y, A2 * (F' u * u) ≤ ∫ u in x..y, F' u * θ u :=
    intervalIntegral.integral_mono_on hxy (h2.const_mul A2) h1 fun u hu => by
      nlinarith [mul_le_mul_of_nonpos_left (hθ u hu.1 hu.2).2 (hF'0 u hu)]
  have hup : ∫ u in x..y, F' u * θ u ≤ ∫ u in x..y, A1 * (F' u * u) :=
    intervalIntegral.integral_mono_on hxy h1 (h2.const_mul A1) fun u hu => by
      nlinarith [mul_le_mul_of_nonpos_left (hθ u hu.1 hu.2).1 (hF'0 u hu)]
  rw [intervalIntegral.integral_const_mul, hQ] at hlo hup
  have hFy := hF0 y ⟨hxy, le_rfl⟩
  have hFx := hF0 x ⟨le_rfl, hxy⟩
  have hθy := hθ y hxy le_rfl
  have hθx := hθ x le_rfl hxy
  have a := mul_le_mul_of_nonneg_left hθy.1 hFy
  have b := mul_le_mul_of_nonneg_left hθy.2 hFy
  have c := mul_le_mul_of_nonneg_left hθx.1 hFx
  have d := mul_le_mul_of_nonneg_left hθx.2 hFx
  constructor <;> linarith

-- A lower bound for the sum of reciprocals of the primes of a window.
/-- Lower bound for `∑ 1/p` over the primes of `(x, y]`: the weight `1/u` in `weighted_prime_sum_bounds`. -/
theorem prime_inv_sum_lower {x y A1 A2 : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    (A1 * Real.log (y / x) - (A2 - A1)) / Real.log y ≤ ∑ p ∈ primesIn x y, (1 : ℝ) / p := by
  have hx0 : 0 < x := by linarith
  have hu0 : ∀ u ∈ Set.Icc x y, 0 < u := fun u hu => hx0.trans_le hu.1
  have h := (weighted_prime_sum_bounds (fun u => u⁻¹) (fun u => -(u ^ 2)⁻¹) Real.log hx0 hxy
    (fun u hu => hasDerivAt_inv (hu0 u hu).ne')
    (((continuousOn_id.pow 2).inv₀ fun u hu => pow_ne_zero 2 (hu0 u hu).ne').neg)
    (fun u hu => Real.hasDerivAt_log (hu0 u hu).ne')
    (fun u hu => inv_nonneg.2 (hu0 u hu).le)
    (fun u _ => neg_nonpos.2 (by positivity)) hθ).2
  rw [mul_inv_cancel₀ hx0.ne', mul_one, ← Real.log_div (hx0.trans_le hxy).ne' hx0.ne'] at h
  rw [div_le_iff₀ (Real.log_pos (hx.trans_le hxy)), Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨h1, h2, _⟩ := mem_primesIn hx0.le hp
  have hp0 : (0 : ℝ) < p := by linarith
  rw [one_div, mul_comm (p : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log hp0 h2) (inv_nonneg.2 hp0.le)

end PrimeWindow

section W2Partition
open Finset

noncomputable section
open Classical

-- Says that every prime factor of m is above T.
def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

-- The sum of reciprocals of the numbers from x/4 to x with no prime factor up to T.
def roughSum (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

end

end W2Partition

-- The excess with level and height written as exponentials.
/-- `D(z,t) = H_t(z)/(b rho_t) - 1`, `b = log 4`; `H_t(z) = H (exp t) (exp z)`
(`m ≥ 2`, `e^(z-b) < m ≤ e^z`, all primes of `m` `> e^t`). -/
noncomputable def excessExp (z t : ℝ) : ℝ :=
  roughSum (Real.exp t) (Real.exp z) / (Real.log 4 * mertensProduct t) - 1

-- The same excess with the prime product given as a function.
/-- `excessExp` with the density `ρ` as a parameter: `excessExp = excessWith mertensProduct`; with `ρ t = c / (log 4 * t)` it reads `t H / c - 1`. -/
noncomputable def excessWith (ρ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  roughSum (Real.exp t) (Real.exp z) / (Real.log 4 * ρ t) - 1

/-- (1) `H` counts only primes when `x ≤ T^2`. -/
theorem wp_H_prime_only {T x : ℝ} (hT : 1 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 2) :
    roughSum T x = ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ x < 4 * (p : ℝ) ∧ T < (p : ℝ)), (1 : ℝ) / p := by
  classical
  unfold roughSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, h4, hr⟩
    have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 hm.2
    have hm1 : m ≠ 1 := by omega
    have hTm : T < (m.minFac : ℝ) := hr _ (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
    have hpr : m.Prime := by
      by_contra hnp
      have h2 := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
      have h3 : ((m.minFac : ℝ)) ^ 2 ≤ m := by exact_mod_cast h2
      nlinarith
    exact ⟨hm, hpr, h4, hr m hpr dvd_rfl⟩
  · rintro ⟨hm, hp, h4, hT'⟩
    refine ⟨hm, h4, ?_⟩
    intro q hq hqm
    have : q = m := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqm
    subst this
    exact hT'

-- The rough sum is never negative.
theorem roughSum_nonneg (T x : ℝ) : 0 ≤ roughSum T x := by
  unfold roughSum
  exact Finset.sum_nonneg (fun m _ => by positivity)

theorem wp_exp_sq {t z : ℝ} (hz : z ≤ 2 * t) : Real.exp z ≤ Real.exp t ^ 2 := by
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; linarith)

namespace R1Log
open PrimeWindow

/-- Upper bound for `∑ 1/m` over primes in `(exp a, exp z]` with `a = max t (z - log 4)`: the weight
`1/(u log u)` in `weighted_prime_sum_bounds`. -/
theorem r1_Hprimes_upper {t z A1 A2 : ℝ} (hs0 : 0 < max t (z - Real.log 4))
    (hsz : max t (z - Real.log 4) ≤ z)
    (hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ θ u ∧ θ u ≤ A2 * u)
    (S : Finset ℕ)
    (hS : ∀ m ∈ S, m.Prime ∧ Real.exp z < 4 * (m : ℝ) ∧ (m : ℝ) ≤ Real.exp z ∧ Real.exp t < m) :
    ∑ m ∈ S, (1 : ℝ) / m ≤
      A2 * (Real.log z - Real.log (max t (z - Real.log 4))) +
        (A2 - A1) / max t (z - Real.log 4) := by
  have hx : 1 < Real.exp (max t (z - Real.log 4)) := Real.one_lt_exp_iff.2 hs0
  have hu1 : ∀ u ∈ Set.Icc (Real.exp (max t (z - Real.log 4))) (Real.exp z),
      0 < u ∧ 0 < Real.log u := fun u hu =>
    ⟨by linarith [hu.1], Real.log_pos (hx.trans_le hu.1)⟩
  have hne : ∀ u ∈ Set.Icc (Real.exp (max t (z - Real.log 4))) (Real.exp z),
      u * Real.log u ≠ 0 := fun u hu => (mul_pos (hu1 u hu).1 (hu1 u hu).2).ne'
  have hc : ContinuousOn Real.log (Set.Icc (Real.exp (max t (z - Real.log 4))) (Real.exp z)) :=
    Real.continuousOn_log.mono fun u hu => (hu1 u hu).1.ne'
  have h := (weighted_prime_sum_bounds (fun u => (u * Real.log u)⁻¹)
    (fun u => -(Real.log u + 1) / (u * Real.log u) ^ 2) (fun u => Real.log (Real.log u))
    (Real.exp_pos _) (Real.exp_le_exp.2 hsz)
    (fun u hu => (Real.hasDerivAt_mul_log (hu1 u hu).1.ne').inv (hne u hu))
    ((hc.add continuousOn_const).neg.div ((continuousOn_id.mul hc).pow 2)
      fun u hu => pow_ne_zero 2 (hne u hu))
    (fun u hu => ((Real.hasDerivAt_log (hu1 u hu).1.ne').log (hu1 u hu).2.ne').congr_deriv
      (by rw [mul_inv, div_eq_mul_inv]))
    (fun u hu => inv_nonneg.2 (mul_pos (hu1 u hu).1 (hu1 u hu).2).le)
    (fun u hu => div_nonpos_of_nonpos_of_nonneg (by linarith [(hu1 u hu).2]) (sq_nonneg _)) hθ).1
  rw [Real.log_exp, Real.log_exp, mul_inv, mul_inv_cancel_left₀ (Real.exp_ne_zero _),
    ← div_eq_mul_inv, add_comm] at h
  refine le_trans ?_ h
  have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hsub : S ⊆ primesIn (Real.exp (max t (z - Real.log 4))) (Real.exp z) := by
    intro m hm
    obtain ⟨hp, h4, hle, ht⟩ := hS m hm
    rw [primesIn, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor hle⟩, hp⟩
    rw [Nat.floor_lt (Real.exp_pos _).le, Real.exp_monotone.map_max]
    exact max_lt ht (by rw [e4]; linarith)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq
    (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨h1, _, _⟩ := mem_primesIn (Real.exp_pos _).le hp
  have hl : Real.log p ≠ 0 := (Real.log_pos (hx.trans h1)).ne'
  field_simp

end R1Log

-- ===== the window bound with the variable lower pair, t0 = 20 =====
namespace WindowStep

open PrimeWindow R1Log

-- Close bounds for log 4.
theorem log4_bounds : (13862943606 : ℝ) / 10 ^ 10 < Real.log 4 ∧ Real.log 4 < 13862943616 / 10 ^ 10 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  rw [h4]
  constructor <;> norm_num at a b ⊢ <;> linarith

/-- the premise `thetaL`: the lower bound of theta from the exponential of 20 on. -/
def ThetaL : Prop := ∀ x : ℝ, Real.exp 20 ≤ x → (989661 / 1000000) * x ≤ Chebyshev.theta x

-- The lower bound of the theta function in the form used from time 20 on.
theorem theta_lower (hthL : ThetaL) {s y : ℝ} (hs : 20 ≤ s) (hy : Real.exp s ≤ y) :
    (989661 / 1000000) * y ≤ Chebyshev.theta y :=
  hthL y ((Real.exp_le_exp.2 hs).trans hy)

-- The rough sum at time t and height z, from the two bounds of theta.
theorem w20_H_upper {t z A2 : ℝ} (ht : 0 < t) (htz : t ≤ z) (hz2 : z ≤ 2 * t)
    (hL : ∀ y : ℝ, Real.exp (max t (z - Real.log 4)) ≤ y →
        (989661 / 1000000) * y ≤ Chebyshev.theta y)
    (hU : ∀ y : ℝ, Real.exp (max t (z - Real.log 4)) ≤ y → Chebyshev.theta y ≤ A2 * y) :
    roughSum (Real.exp t) (Real.exp z) ≤
      A2 * (Real.log z - Real.log (max t (z - Real.log 4))) +
        (A2 - 989661 / 1000000) / max t (z - Real.log 4) := by
  have hs0 : 0 < max t (z - Real.log 4) := lt_of_lt_of_le ht (le_max_left _ _)
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsz : max t (z - Real.log 4) ≤ z := max_le htz (by linarith)
  have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      (989661 / 1000000) * u ≤ Chebyshev.theta u ∧
        Chebyshev.theta u ≤ A2 * u := fun u hu _ => ⟨hL u hu, hU u hu⟩
  rw [wp_H_prime_only (T := Real.exp t) (Real.one_le_exp ht.le) (Real.exp_pos z).le
    (wp_exp_sq hz2)]
  refine r1_Hprimes_upper hs0 hsz hθ _ ?_
  intro m hm
  simp only [Finset.mem_filter] at hm
  obtain ⟨hmI, hp, h4, hT⟩ := hm
  exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 (Finset.mem_Icc.1 hmI).2, hT⟩

/-- the window bound: `θ y ≤ A2 y` for `y ≥ exp T1`, `20 ≤ T1 ≤ t`, and the lower bound of theta. -/
theorem w20_master {ρ : ℝ → ℝ} (hthL : ThetaL) {t r A2 c T1 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * ρ t) :
    excessWith ρ (r * t) t ≤ t / c * (A2 * (Real.log (r * t) - Real.log (max t (r * t - Real.log 4))) +
        (A2 - 989661 / 1000000) / max t (r * t - Real.log 4)) - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ht : Real.log 4 < t := by linarith
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hrt : t ≤ r * t := by nlinarith
  have hH := w20_H_upper (A2 := A2) ht0 hrt (by nlinarith)
    (fun y hy => theta_lower hthL (by linarith [le_max_left t (r * t - Real.log 4)]) hy)
    (fun y hy => hU y ((Real.exp_le_exp.2 (hT1t.trans (le_max_left _ _))).trans hy))
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : roughSum (Real.exp t) (Real.exp (r * t)) / (Real.log 4 * ρ t) ≤
      roughSum (Real.exp t) (Real.exp (r * t)) / (c / t) :=
    div_le_div_of_nonneg_left (roughSum_nonneg _ _) hct hrho_lo
  have h3 : roughSum (Real.exp t) (Real.exp (r * t)) / (c / t) =
      t / c * roughSum (Real.exp t) (Real.exp (r * t)) := by field_simp
  have h4 : t / c * roughSum (Real.exp t) (Real.exp (r * t)) ≤ t / c * (A2 * (Real.log (r * t) -
      Real.log (max t (r * t - Real.log 4))) + (A2 - 989661 / 1000000) / max t (r * t - Real.log 4)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  unfold excessWith
  linarith

theorem neg_log_le_series {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -Real.log (1 - y) ≤ y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / (1 - y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y)
    (by rw [abs_of_nonneg hy0]; exact hy1) 4
  rw [abs_of_nonneg hy0] at h
  have h2 := (abs_le.1 h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  nlinarith [h2]

/-- the key bound for `r ∈ [1,2]`, `t ≥ T1 ≥ 20`, upper constant `A2` valid from `exp T1`. -/
theorem w20_key {ρ : ℝ → ℝ} (hthL : ThetaL) {t r A2 c T1 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c) (hA2 : 1 ≤ A2)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * ρ t) :
    excessWith ρ (r * t) t ≤ (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 989661 / 1000000)) / c - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht : Real.log 4 < t := by linarith
  have ht0 : 0 < t := by linarith
  have h := w20_master hthL hT1 hT1t hr1 hr2 hc hU hrho_lo
  set s := max t (r * t - Real.log 4) with hs
  have hst : t ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsb : r * t - Real.log 4 ≤ s := le_max_right _ _
  have hlog : Real.log (r * t) - Real.log s ≤ Real.log (1 + Real.log 4 / t) := by
    rw [← Real.log_div (by positivity) hs0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hs0]
    have h1 : Real.log 4 / t * s ≥ Real.log 4 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ ht0]
      nlinarith
    have : (1 + Real.log 4 / t) * s = s + Real.log 4 / t * s := by ring
    linarith
  have hA2' : 0 ≤ A2 := by linarith
  have d1 : (A2 - 989661 / 1000000) / s ≤ (A2 - 989661 / 1000000) / t :=
    div_le_div_of_nonneg_left (by linarith) ht0 hst
  have h2 : A2 * (Real.log (r * t) - Real.log s) + (A2 - 989661 / 1000000) / s ≤
      A2 * Real.log (1 + Real.log 4 / t) + (A2 - 989661 / 1000000) / t :=
    add_le_add (mul_le_mul_of_nonneg_left hlog hA2') d1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t / c by positivity)
  have h4 : t / c * (A2 * Real.log (1 + Real.log 4 / t) + (A2 - 989661 / 1000000) / t) =
      (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 989661 / 1000000)) / c := by
    generalize Real.log (1 + Real.log 4 / t) = L
    field_simp
  linarith

/-- far window `r ≥ ra ≥ 1.07`, `t ≥ 20`: `s = r t - b`; abstract `bu ≥ log 4`, `bu ≤ 1.4`. -/
theorem w20_far_aux {ρ : ℝ → ℝ} (hthL : ThetaL) {t r ra A2 c bu : ℝ} (hra : 107 / 100 ≤ ra) (hr : ra ≤ r)
    (hr2 : r ≤ 2) (ht : 20 ≤ t) (hc : 0 < c) (hA2 : 1 ≤ A2) (hbu : Real.log 4 ≤ bu)
    (hbu2 : bu ≤ 14 / 10)
    (hU : ∀ y : ℝ, Real.exp 20 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * ρ t) :
    excessWith ρ (r * t) t ≤ (A2 * (bu / ra) *
        (1 + (bu / (20 * ra)) / 2 + (bu / (20 * ra)) ^ 2 / 3 + (bu / (20 * ra)) ^ 3 / 4 +
          (bu / (20 * ra)) ^ 4 / (1 - bu / (20 * ra))) +
      (A2 - 989661 / 1000000) / (ra - bu / 20)) / c - 1 := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hb14 : Real.log 4 ≤ 14 / 10 := by linarith
  have hstt : t ≤ r * t - Real.log 4 := by nlinarith
  have h := w20_master hthL (T1 := 20) (le_refl _) ht hr1 hr2 hc hU hrho_lo
  rw [max_eq_right hstt] at h
  set b := Real.log 4 with hbdef
  have hrt0 : 0 < r * t := by positivity
  have hs0 : 0 < r * t - b := by linarith
  have hra0 : 0 < ra := by linarith
  have hbu0 : 0 ≤ bu := by linarith
  have hy0 : 0 ≤ b / (r * t) := by positivity
  have h20 : 20 * ra ≤ r * t := by nlinarith
  have hyy : b / (r * t) ≤ bu / (20 * ra) :=
    div_le_div₀ hbu0 hbu (by positivity) h20
  have hy0lt : bu / (20 * ra) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hylt : b / (r * t) < 1 := lt_of_le_of_lt hyy hy0lt
  set y := b / (r * t) with hy
  set y0 := bu / (20 * ra) with hy0def
  have hlogeq : Real.log (r * t) - Real.log (r * t - b) = -Real.log (1 - y) := by
    have e1 : 1 - y = (r * t - b) / (r * t) := by
      rw [hy]; field_simp
    rw [e1, Real.log_div hs0.ne' hrt0.ne']; ring
  have hser := neg_log_le_series hy0 hylt
  have hty : t * y = b / r := by rw [hy]; field_simp
  -- t * S(y) = (b/r) * G(y)
  have hSG : y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / (1 - y) =
      y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by ring
  have hG : 1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y) ≤
      1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0) := by
    have a1 : y / 2 ≤ y0 / 2 := by linarith
    have a2 : y ^ 2 / 3 ≤ y0 ^ 2 / 3 := by
      have := pow_le_pow_left₀ hy0 hyy 2; linarith
    have a3 : y ^ 3 / 4 ≤ y0 ^ 3 / 4 := by
      have := pow_le_pow_left₀ hy0 hyy 3; linarith
    have a4 : y ^ 4 / (1 - y) ≤ y0 ^ 4 / (1 - y0) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hy0 hyy 4) (by linarith) (by linarith)
    linarith
  have hGpos : 0 ≤ 1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y) := by
    have : 0 < 1 - y := by linarith
    positivity
  have hbr' : b / r ≤ bu / ra := div_le_div₀ hbu0 hbu hra0 hr
  have hbr0 : 0 ≤ b / r := by positivity
  have hA2' : 0 ≤ A2 := by linarith
  have hterm1 : t * (A2 * (Real.log (r * t) - Real.log (r * t - b))) ≤
      A2 * (bu / ra) * (1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0)) := by
    rw [hlogeq]
    have h1 : t * (A2 * -Real.log (1 - y)) ≤ t * (A2 * (y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 +
        y ^ 4 / (1 - y)))) := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      apply mul_le_mul_of_nonneg_left _ hA2'
      rw [← hSG]; linarith
    have h2 : t * (A2 * (y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)))) =
        A2 * (b / r) * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by
      rw [← hty]; ring
    rw [h2] at h1
    refine h1.trans ?_
    apply mul_le_mul _ hG hGpos (by positivity)
    exact mul_le_mul_of_nonneg_left hbr' hA2'
  -- P = r - b/t
  have hP : r * t - b = t * (r - b / t) := by field_simp
  have hbt : b / t ≤ bu / 20 := div_le_div₀ hbu0 hbu (by norm_num) ht
  have hQ : ra - bu / 20 ≤ r - b / t := by linarith
  have hQ0 : 0 < ra - bu / 20 := by linarith
  have hP0 : 0 < r - b / t := by linarith
  have hterm2 : (A2 - 989661 / 1000000) / (r - b / t) ≤ (A2 - 989661 / 1000000) / (ra - bu / 20) :=
    div_le_div_of_nonneg_left (by linarith) hQ0 hQ
  have hexp : ∀ X : ℝ, t / c * (A2 * X + (A2 - 989661 / 1000000) / (r * t - b)) =
      (t * (A2 * X) + (A2 - 989661 / 1000000) / (r - b / t)) / c := by
    intro X
    have hPt : r - b / t = (r * t - b) / t := by field_simp
    rw [hPt]
    have h1 : r * t - b ≠ 0 := hs0.ne'
    have h2 : t ≠ 0 := ht0.ne'
    generalize r * t - b = s at h1 ⊢
    field_simp
  rw [hexp (Real.log (r * t) - Real.log (r * t - b))] at h
  have h5 : (t * (A2 * (Real.log (r * t) - Real.log (r * t - b))) +
        (A2 - 989661 / 1000000) / (r - b / t)) / c ≤
      (A2 * (bu / ra) * (1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0)) +
        (A2 - 989661 / 1000000) / (ra - bu / 20)) / c :=
    div_le_div_of_nonneg_right (add_le_add hterm1 hterm2) hc.le
  linarith

end WindowStep

-- ===== the step function =====
-- The step function with an exponential tail, from a given start on.
/-- `nodes = [(b₀,v₀), …]`: `f x = v_i` on `[b_{i-1}, b_i)` (`b_{-1} = a`), then `C exp(-al (x - b_last))`. -/
noncomputable def stepTailFrom : List (ℚ × ℚ) → ℚ → ℚ → ℚ → ℝ → ℝ
  | [], a, C, al, x => (C : ℝ) * Real.exp (-(al : ℝ) * (x - (a : ℝ)))
  | (b, v) :: rest, _, C, al, x => if x < (b : ℝ) then (v : ℝ) else stepTailFrom rest b C al x

-- The step function with an exponential tail that starts at 1.
/-- The step function with exponential tail, starting at `1`. -/
noncomputable def stepTail (nodes : List (ℚ × ℚ)) (C al : ℚ) : ℝ → ℝ := stepTailFrom nodes 1 C al

-- ===== the rational checks and the assembly =====
namespace WindowStep

open PrimeWindow R1Log

-- The relative error of the upper bound of theta from time 20 on.
def thetaErr : ℚ := 10611 / 1000000

/-- premise: the upper bound of theta from the exponential of 20 on. It is what the window bounds assume of
theta from above. -/
def LevelsOK : Prop := ∀ x : ℝ, Real.exp 20 ≤ x → Chebyshev.theta x ≤ (1 + (thetaErr : ℝ)) * x

-- The premise that the prime product is not below its expected value times a constant.
/-- The Mertens premise of the window bounds from `t0 = 20`, `c = .77077` (= `LibraryBridge.mertensProduct_lower`). -/
def ProductLow (ρ : ℝ → ℝ) : Prop := ∀ t : ℝ, 20 ≤ t → (77077 / 100000 : ℝ) / t ≤ Real.log 4 * ρ t

-- A rational number just above log 4.
def logFourUp : ℚ := 13862943616 / 10 ^ 10
-- The constant in the lower bound of the prime product.
def productConst : ℚ := 77077 / 100000

-- The value of the window bound for ratios from a given point up to 2; 2095/100000 is the gap of the two
-- bounds of theta.
def farValue (ra : ℚ) : ℚ :=
  ((1 + thetaErr) * (logFourUp / ra) * (1 + (logFourUp / (20 * ra)) / 2 + (logFourUp / (20 * ra)) ^ 2 / 3 +
      (logFourUp / (20 * ra)) ^ 3 / 4 + (logFourUp / (20 * ra)) ^ 4 / (1 - logFourUp / (20 * ra))) +
    (2095 / 100000) / (ra - logFourUp / 20)) / productConst - 1

-- The window bound for ratios from 1 to 2: at most .86 at every time from 20 on, and at most .83 at time 20.
theorem near_bound {ρ : ℝ → ℝ} (hthL : ThetaL) (hbr : ProductLow ρ) (hlev : LevelsOK)
    {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (∀ t : ℝ, 20 ≤ t → excessWith ρ (r * t) t ≤ 86 / 100) ∧ excessWith ρ (r * 20) 20 ≤ 83 / 100 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have key : ∀ t L : ℝ, 20 ≤ t → t * Real.log (1 + Real.log 4 / t) ≤ L → excessWith ρ (r * t) t ≤
      ((1 + (thetaErr : ℝ)) * L + (1 + (thetaErr : ℝ) - 989661 / 1000000)) / (77077 / 100000) - 1 := by
    intro t L ht hL
    have h := w20_key hthL (le_refl (20 : ℝ)) ht hr1 hr2 (by norm_num) (A2 := 1 + (thetaErr : ℝ))
      (by norm_num [thetaErr]) hlev (hbr t ht)
    have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + (thetaErr : ℝ) by norm_num [thetaErr])
    exact h.trans (sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) 1)
  refine ⟨fun t ht => (key t (1386295 / 1000000) ht ?_).trans (by norm_num [thetaErr]),
    (key 20 (1342 / 1000) le_rfl ?_).trans (by norm_num [thetaErr])⟩
  · have h := Real.log_le_sub_one_of_pos (x := 1 + Real.log 4 / t) (by positivity)
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ t by linarith)
    have e : t * (1 + Real.log 4 / t - 1) = Real.log 4 := by
      have : t ≠ 0 := by linarith
      field_simp; ring
    linarith
  · have h : Real.log (1 + Real.log 4 / 20) ≤ 671 / 10000 :=
      (Real.log_le_iff_le_exp (by positivity)).2
        (le_trans (by linarith) (Real.quadratic_le_exp_of_nonneg (by norm_num)))
    linarith

-- The window bound for ratios from 1.07 to 2.
theorem far_bound {ρ : ℝ → ℝ} (hthL : ThetaL) (hbr : ProductLow ρ) (hlev : LevelsOK) {a : ℚ} (ha : 107 / 100 ≤ a)
    {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r) (hr2 : r ≤ 2) :
    excessWith ρ (r * t) t ≤ (farValue a : ℝ) := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ha' : (107 / 100 : ℝ) ≤ a := by
    have := (Rat.cast_le (K := ℝ)).2 ha
    push_cast at this
    exact this
  refine le_of_le_of_eq (w20_far_aux (bu := (13862943616 / 10 ^ 10 : ℝ)) (A2 := 1 + (thetaErr : ℝ)) hthL ha' har hr2 ht
    (by norm_num) (by norm_num [thetaErr]) hbh.le (by norm_num)
    hlev (hbr t ht)) ?_
  simp only [farValue, logFourUp, productConst, thetaErr]
  push_cast
  ring

-- The right end of the last step of a list of nodes.
def lastNode : List (ℚ × ℚ) → ℚ → ℚ
  | [], a => a
  | (b, _) :: rest, _ => lastNode rest b


-- ===== the excess at the start, hD0 =====

-- A list of nodes passes if it goes up and each value leaves room 3/200 above `farValue` at the node before.
def farChk2 : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, v) :: rest, a => decide (a < b ∧ farValue a + 3 / 200 ≤ v) && farChk2 rest b

theorem lastB_ge2 : ∀ (rest : List (ℚ × ℚ)) (b : ℚ), farChk2 rest b = true → b ≤ lastNode rest b
  | [], b, _ => by simp [lastNode]
  | (b2, v) :: rest, b, h => by
      simp only [farChk2, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [lastNode]
      exact le_trans h.1.1.le (lastB_ge2 rest b2 h.2)

-- A list of nodes that passes its check bounds the window for every ratio that it covers.
theorem far_check_ok {ρ : ℝ → ℝ} (hthL : ThetaL) (hbr : ProductLow ρ) (hlev : LevelsOK) :
    ∀ (nodes : List (ℚ × ℚ)) (a : ℚ), farChk2 nodes a = true → 107 / 100 ≤ a → lastNode nodes a ≤ 2 →
      ∀ (C al : ℚ) (r : ℝ), (a : ℝ) ≤ r → r < (lastNode nodes a : ℝ) →
        (∀ t : ℝ, 20 ≤ t → excessWith ρ (r * t) t ≤ stepTailFrom nodes a C al r) ∧
        excessWith ρ (r * 20) 20 ≤ stepTailFrom nodes a C al r - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, _, _, C, al, r, har, hrl => by
      simp only [lastNode] at hrl
      linarith
  | (b, v) :: rest, a, h, ha, hl, C, al, r, har, hrl => by
      simp only [farChk2, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hv⟩, hrest⟩ := h
      simp only [lastNode] at hl hrl
      by_cases hrb : r < (b : ℝ)
      · simp only [stepTailFrom, if_pos hrb]
        have hr2 : r ≤ 2 := by
          have : (b : ℝ) ≤ (lastNode rest b : ℝ) := by exact_mod_cast lastB_ge2 rest b hrest
          have h2 : (lastNode rest b : ℝ) ≤ 2 := by exact_mod_cast hl
          linarith
        have hv'' : (farValue a : ℝ) + 3 / 200 ≤ (v : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).2 hv
          push_cast at this
          exact this
        have hE : Real.exp (-(20 * (r - 1))) ≤ 1 / 2 := by
          rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_le_exp, one_div, Real.log_inv]
          have : (107 / 100 : ℝ) ≤ a := by
            have := (Rat.cast_le (K := ℝ)).2 ha
            push_cast at this
            exact this
          linarith [Real.log_two_lt_d9]
        exact ⟨fun t ht => (far_bound hthL hbr hlev ha ht har hr2).trans (by linarith),
          (far_bound hthL hbr hlev ha (le_refl (20 : ℝ)) har hr2).trans (by linarith)⟩
      · simp only [stepTailFrom, if_neg hrb]
        have hb : (107 / 100 : ℚ) ≤ b := by linarith
        exact far_check_ok hthL hbr hlev rest b hrest hb hl C al r (not_lt.1 hrb) hrl

/-- The node values after the left ends `214 / 200` to `360 / 200`, in units of `1 / 100000`: they pass
`farChk2`. -/
def farValues : List ℕ :=
  [84648, 83676, 82720, 81778, 80850, 79936, 79034, 78145, 77268, 76401, 75546, 74701, 73866, 73041, 72226,
   71419, 70621, 69832, 69052, 68279, 67515, 66758, 66009, 65267, 64532, 63805, 63084, 62370, 61663, 60962,
   60268, 59579, 58898, 58222, 57552, 56888, 56229, 55577, 54930, 54288, 53652, 53021, 52396, 51775, 51160,
   50550, 49945, 49345, 48749, 48159, 47573, 46991, 46415, 45843, 45275, 44712, 44153, 43599, 43048, 42502,
   41961, 41423, 40889, 40360, 39834, 39312, 38795, 38281, 37771, 37264, 36762, 36263, 35767, 35275, 34787,
   34303, 33821, 33344, 32869, 32398, 31931, 31466, 31005, 30547, 30093, 29641, 29193, 28747, 28305, 27866,
   27430, 26997, 26566, 26139, 25714, 25293, 24874, 24458, 24045, 23634, 23226, 22821, 22419, 22019, 21621,
   21227, 20835, 20445, 20058, 19673, 19291, 18912, 18534, 18159, 17787, 17417, 17049, 16683, 16320, 15959,
   15600, 15243, 14889, 14537, 14187, 13839, 13493, 13149, 12808, 12468, 12130, 11795, 11461, 11130, 10800,
   10473, 10147, 9823, 9501, 9181, 8863, 8547, 8232, 7920, 7609, 7300, 6993]

def farNodes : List (ℚ × ℚ) := (farValues.zipIdx 215).map fun p => ((p.2 : ℚ) / 200, (p.1 : ℚ) / 100000)

-- The nodes of the step function for ratios from 1 to 1.805.
/-- the nodes of `f` on `[1, 1.805)`. -/
def lowRatioNodes : List (ℚ × ℚ) := (41 / 40, 872 / 1000) :: (107 / 100, 86 / 100) :: farNodes

def far2_ok : farChk2 farNodes (107 / 100) = true := by decide +kernel
def lastB_farD : lastNode farNodes (107 / 100) = 361 / 200 := by decide +kernel
end WindowStep

namespace WindowStep

-- Both upper window bounds for ratios below 1.805.
/-- both windows, `r < 1.805`: the conjunction of `hD` (`t ≥ 20`) and `hD0` (`t = 20`, `kappa = 3/100`). -/
theorem excess_le_step {ρ : ℝ → ℝ} (hthL : ThetaL) (hbr : ProductLow ρ) (hlev : LevelsOK) (C al : ℚ) :
    ∀ r : ℝ, 1 ≤ r → r < 361 / 200 →
      (∀ t : ℝ, 20 ≤ t → excessWith ρ (r * t) t ≤ stepTail lowRatioNodes C al r) ∧
      excessWith ρ (r * 20) 20 ≤ stepTail lowRatioNodes C al r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  intro r hr1 hr2
  unfold stepTail lowRatioNodes
  simp only [stepTailFrom]
  have hE0 : Real.exp (-(20 * (r - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases hr : r < ((107 / 100 : ℚ) : ℝ)
  · obtain ⟨ha, hb⟩ := near_bound hthL hbr hlev hr1 (show r ≤ 2 by push_cast at hr; linarith)
    have hv : (86 / 100 : ℝ) ≤ if r < ((41 / 40 : ℚ) : ℝ) then ((872 / 1000 : ℚ) : ℝ) else
        if r < ((107 / 100 : ℚ) : ℝ) then ((86 / 100 : ℚ) : ℝ) else stepTailFrom farNodes (107 / 100) C al r := by
      rw [if_pos hr]; split_ifs <;> norm_num
    exact ⟨fun t ht => (ha t ht).trans hv, by linarith⟩
  · rw [if_neg (fun h => hr (h.trans (by norm_num))), if_neg hr]
    have hl := lastB_farD
    have ha : (107 / 100 : ℝ) ≤ r := by push_cast at hr; linarith
    exact far_check_ok hthL hbr hlev _ (107 / 100) far2_ok (by norm_num)
      (by rw [hl]; norm_num) C al r (by push_cast; linarith)
      (by rw [hl]; push_cast; linarith)

end WindowStep

/-! ## The premises about theta -/

-- The premise on the lower bound of theta holds.
theorem theta_lower_holds : WindowStep.ThetaL := ThetaSharp.theta_lower_twenty

-- The premise on the upper bound of theta holds.
theorem theta_levels_hold : WindowStep.LevelsOK := fun x hx => by
  simpa [WindowStep.thetaErr] using ThetaSharp.theta_upper_twenty x hx

-- ===== the windows of the third kind =====
section WayTwoBuchstab
open Finset

noncomputable section
open Classical

-- A whole number is above p minus one half exactly when it is at least p.
lemma half_lt_iff_le (p q : ℕ) : ((p : ℝ) - 1 / 2 < q) ↔ p ≤ q := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · intro h
    have : (p : ℝ) ≤ q := by exact_mod_cast h
    linarith

-- Being rough above p minus one half means that every prime factor is at least p.
/-- `rough (p - 1/2)` means all prime factors are `≥ p`. -/
lemma rough_half_iff (p : ℕ) (m : ℕ) :
    rough ((p : ℝ) - 1 / 2) m ↔ ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q := by
  constructor
  · intro h q hq hqm
    have := h q hq hqm
    by_contra hlt
    push Not at hlt
    have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · intro h q hq hqm
    have := h q hq hqm
    have : (p : ℝ) ≤ q := by exact_mod_cast this
    linarith

lemma wb_minFac (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    (p * m).minFac = p := by
  have hpm : p * m ≠ 1 := by
    intro h1
    exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
  have hq : (p * m).minFac.Prime := Nat.minFac_prime hpm
  have hle : (p * m).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  rcases (Nat.Prime.dvd_mul hq).1 (Nat.minFac_dvd (p * m)) with h1 | h1
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
  · exact le_antisymm hle (h _ hq h1)

-- The rough sum splits into its primes and the rest by the least prime factor.
theorem roughSum_split (T x : ℝ) (hT : 0 ≤ T) (hx : 0 ≤ x) :
    roughSum T x = (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (x / p) := by
  unfold roughSum
  set F := (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m) with hF
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun m : ℕ => m.Prime) (fun m => (1 : ℝ) / m)
  rw [← hsplit]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h2, hm⟩, h4, hr⟩, hp⟩
      exact ⟨⟨h2, hm⟩, hp, hr m hp dvd_rfl, h4⟩
    · rintro ⟨⟨h2, hm⟩, hp, hTm, h4⟩
      exact ⟨⟨⟨h2, hm⟩, h4, fun q hq hqm => by
        have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqm
        rw [this]; exact hTm⟩, hp⟩
  · -- composite part
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, m'⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz
      obtain ⟨⟨⟨hp2, hpx⟩, hpp, hTp, hpp2⟩, ⟨hm2, hm'x⟩, h4, hr⟩ := hz
      have hr' := (rough_half_iff p m').1 hr
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hmx : (m' : ℝ) ≤ x / p := le_trans (by exact_mod_cast hm'x) (Nat.floor_le (div_nonneg hx hp0.le))
      have h4' : x < 4 * (m' : ℝ) * p := by
        rw [div_lt_iff₀ hp0] at h4; exact h4
      have hpm : ((p * m' : ℕ) : ℝ) = p * m' := Nat.cast_mul _ _
      simp only [Finset.mem_filter, Finset.mem_Icc, hF]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · nlinarith
      · apply Nat.le_floor
        rw [hpm]
        have := (le_div_iff₀ hp0).1 hmx
        linarith
      · rw [hpm]; linarith
      · intro q hq hqm
        rcases (Nat.Prime.dvd_mul hq).1 hqm with h1 | h1
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 h1]; exact hTp
        · have := hr' q hq h1
          have : (p : ℝ) ≤ q := by exact_mod_cast this
          linarith
      · intro hpr
        have := (Nat.not_prime_mul (by omega : p ≠ 1) (by omega : m' ≠ 1))
        exact this hpr
    · rintro ⟨p, m'⟩ hz ⟨p', m''⟩ hz' heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz hz'
      obtain ⟨⟨⟨hp2, hpx⟩, hpp, hTp, hpp2⟩, ⟨hm2, hm'x⟩, h4, hr⟩ := hz
      obtain ⟨⟨⟨hq2, hqx⟩, hqp, hTq, hqq2⟩, ⟨hn2, hn'x⟩, h4', hr2⟩ := hz'
      simp only at heq
      have e1 := wb_minFac p m' hpp (by omega) ((rough_half_iff p m').1 hr)
      have e2 := wb_minFac p' m'' hqp (by omega) ((rough_half_iff p' m'').1 hr2)
      have hpp' : p = p' := by rw [← e1, ← e2, heq]
      subst hpp'
      have : m' = m'' := Nat.eq_of_mul_eq_mul_left hpp.pos heq
      subst this; rfl
    · intro m hm
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨⟨hm2, hmx⟩, h4, hr⟩, hnp⟩ := hm
      have hm0 : 0 < m := by omega
      have hm1 : m ≠ 1 := by omega
      set p := m.minFac with hpdef
      have hpp : p.Prime := Nat.minFac_prime hm1
      have hpd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨m', hm'⟩ := hpd
      have hsq : p * p ≤ m := by
        have := Nat.minFac_sq_le_self hm0 hnp
        rw [hpdef, ← pow_two]; exact this
      have hp2 := hpp.two_le
      have hm'0 : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h] at hm'; omega
        · exact h
      have hpm' : p ≤ m' := by
        by_contra hlt
        push Not at hlt
        have : p * m' < p * p := Nat.mul_lt_mul_of_pos_left hlt hpp.pos
        omega
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hmR : (m : ℝ) = p * m' := by rw [hm']; push_cast; ring
      have hmxR : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hmx) (Nat.floor_le hx)
      have hTp : T < p := hr p hpp (Nat.minFac_dvd m)
      refine ⟨⟨p, m'⟩, ?_, hm'.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hp2, ?_⟩, hpp, hTp, ?_⟩, ⟨by omega, ?_⟩, ?_, ?_⟩
      · exact le_trans hsq hmx |> fun h => le_trans (Nat.le_mul_self p) h
      · have : ((p * p : ℕ) : ℝ) ≤ m := by exact_mod_cast hsq
        push_cast at this; linarith
      · apply Nat.le_floor
        rw [le_div_iff₀ hp0]
        nlinarith
      · rw [div_lt_iff₀ hp0]
        have := h4
        rw [hmR] at this
        linarith
      · rw [rough_half_iff]
        intro q hq hqm
        have : q ∣ m := by rw [hm']; exact Dvd.dvd.mul_left hqm p
        exact Nat.minFac_le_of_dvd hq.two_le this
    · rintro ⟨p, m'⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hz.1.2.1.pos
      have hm0 : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
      simp only [Nat.cast_mul]
      field_simp

end
end WayTwoBuchstab

-- An upper bound constant of theta is at least the lower bound constant.
theorem theta_gap_nonneg {A1 A2 y0 : ℝ}
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    0 ≤ A2 - A1 := by
  have h := hth (max y0 1) (le_max_left _ _)
  have hp : 0 < max y0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : A1 * max y0 1 ≤ A2 * max y0 1 := h.1.trans h.2
  nlinarith

section WayTwoWindowHigh
open Finset PrimeWindow

noncomputable section
open Classical

-- Log 4 is below 1.3863.
theorem log_four_lt : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; linarith
/-! The general lemmas for the two prime layers of the windows (WindowFrame, UpperWindowStep).
They stand here and not in a new file, because what they use is defined here and every user imports this file. -/

-- The constant of an upper bound of theta is not negative.
/-- An upper bound `θ y ≤ A2 * y` on a half line has `0 ≤ A2`. -/
theorem theta_upper_nonneg {A1 A2 s : ℝ}
    (h : ∀ y : ℝ, Real.exp s ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    0 ≤ A2 :=
  nonneg_of_mul_nonneg_left ((Chebyshev.theta_nonneg _).trans (h _ le_rfl).2) (Real.exp_pos s)

-- A bound for the first prime layer of the recursion in logarithmic form.
/-- The first prime layer (primes `p` above `exp t` with `exp z < 4 p`), bounded in the logarithmic form. -/
theorem log_first_layer_le {t z A1p A2p : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t ≤ z)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y) :
    ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p ≤
      A2p * (Real.log z - Real.log (z - Real.log 4)) + (A2p - A1p) / (z - Real.log 4) := by
  have hb1 := log_four_lt
  have hmax : max t (z - Real.log 4) = z - Real.log 4 := max_eq_right (by linarith)
  have hs0 : 0 < max t (z - Real.log 4) := by rw [hmax]; linarith
  have hsz : max t (z - Real.log 4) ≤ z := by
    rw [hmax]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have h := R1Log.r1_Hprimes_upper hs0 hsz (A1 := A1p) (A2 := A2p) (fun u hu _ => hthp u (by rwa [hmax] at hu))
    ((Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ))) (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨_, hm2⟩, hp, hT, h4⟩ := hm
      exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 hm2, hT⟩)
  rwa [hmax] at h

end
end WayTwoWindowHigh
end

section -- BuchstabRecursion
-- Rough sums of reciprocals, their excess over the expected value, and the recursion over the least prime factor.

/-!
The Buchstab recursion for the rough sums: removing the least prime factor writes the excess at one level
through the excess at lower levels.  `rough`, `roughSum`, `mertensProduct` and `excessExp` are those of
`WindowFrame` and `MertensWindow`; `primeProduct`, `excess`, `l3N` and the rest are defined here.
-/

section WayTwoBuchstab
open Finset

noncomputable section
open Classical

-- The product of 1-1/p over all primes p up to n.
def primeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

-- How the prime product changes from n to n+1.
theorem primeProduct_succ (n : ℕ) :
    primeProduct (n + 1) = if (n + 1).Prime then primeProduct n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) else primeProduct n := by
  unfold primeProduct
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  by_cases h : (n + 1).Prime
  · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]
    ring
  · rw [if_neg h, if_neg h]

-- The drop of the prime product between two levels is an exact sum over the primes between.
/-- THE EXACT WEIGHTS: `rho_T - rho_N = ∑_{T < p ≤ N prime} rho_{p-1}/p` (no prime-number error at all).
Hence the Buchstab layer `∑_p (1/p) H_{p^-}(z - log p)`, written in the normalisation `b rho_{p^-}(1 + D)`,
has the weights `nu_p = rho_{p-1}/p` of total mass exactly `rho_T - rho_N`. -/
theorem primeProduct_telescope (T N : ℕ) (h : T ≤ N) :
    primeProduct T - primeProduct N = ∑ p ∈ (Finset.Ioc T N).filter Nat.Prime, primeProduct (p - 1) / p := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hs := primeProduct_succ N
    have hI : Finset.Ioc T (N + 1) = insert (N + 1) (Finset.Ioc T N) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    by_cases hp : (N + 1).Prime
    · rw [if_pos hp] at hs
      rw [hI, Finset.filter_insert, if_pos hp,
        Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      rw [hs, ← ih]
      ring
    · rw [if_neg hp] at hs
      rw [hI, Finset.filter_insert, if_neg hp, hs]
      exact ih

/-- ONE exact Buchstab layer between two levels `T ≤ N` (reals): the primes `p ∈ (T, N]` split off.
`m = p` itself (prime in the window) and `m = p m'` with `m' ≥ p`, `m' ≥ 2`. -/
theorem s42_layer (T N x : ℝ) (hT : 0 ≤ T) (hTN : T ≤ N) (hx : 0 ≤ x) :
    roughSum T x = roughSum N x
      + (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p)
      + ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x),
          (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (x / p) := by
  have hN : 0 ≤ N := le_trans hT hTN
  rw [roughSum_split T x hT hx, roughSum_split N x hN hx]
  have e1 := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)))
    (fun p : ℕ => N < (p : ℝ)) (fun p => (1 : ℝ) / p)
  have e2 := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x))
    (fun p : ℕ => N < (p : ℝ)) (fun p => (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (x / p))
  rw [Finset.filter_filter, Finset.filter_filter] at e1 e2
  have c1 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)) ∧ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ N < (p : ℝ) ∧ x < 4 * (p : ℝ)) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c⟩
    · rintro ⟨a, d, c⟩; exact ⟨⟨a, lt_of_le_of_lt hTN d, c⟩, d⟩
  have c2 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x) ∧ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ N < (p : ℝ) ∧ (p : ℝ) * p ≤ x) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c⟩
    · rintro ⟨a, d, c⟩; exact ⟨⟨a, lt_of_le_of_lt hTN d, c⟩, d⟩
  have c3 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)) ∧ ¬ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, not_lt.1 d, c⟩
    · rintro ⟨a, b, d, c⟩; exact ⟨⟨a, b, c⟩, not_lt.2 d⟩
  have c4 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x) ∧ ¬ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, not_lt.1 d, c⟩
    · rintro ⟨a, b, d, c⟩; exact ⟨⟨a, b, c⟩, not_lt.2 d⟩
  rw [c1, c3] at e1
  rw [c2, c4] at e2
  linarith

-- ===== the D-form of one exact Buchstab layer =====

-- The prime product is positive.
theorem primeProduct_pos (n : ℕ) : 0 < primeProduct n := by
  unfold primeProduct
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [sub_pos, div_lt_one hp0]
  linarith

-- The relative excess of the rough sum over log 4 times the prime product.
/-- `D` at a real level `T` (cutoff `⌊T⌋`) and real height `x`: `D_T(x) = H_T(x)/(b ρ_T) - 1`, `b = log 4`.
For `T = e^t`, `x = e^z` this is `excessExp z t`. -/
def excess (T x : ℝ) : ℝ := roughSum T x / (Real.log 4 * primeProduct ⌊T⌋₊) - 1

lemma s42_floor_half (p : ℕ) (hp : 1 ≤ p) : ⌊(p : ℝ) - 1 / 2⌋₊ = p - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : q + 1 - 1 = q := by omega
  rw [this, Nat.floor_eq_iff (by push_cast; linarith)]
  push_cast
  constructor <;> linarith

-- The rough sum is zero when its height lies below the level.
/-- below the level `p - 1/2` nothing survives at height `y < p`: `H_{p-1/2}(y) = 0`
(so `D_{p^-}(y) = -1`). -/
lemma roughSum_zero_half (p : ℕ) (hp : 2 ≤ p) (y : ℝ) (hy : y < p) : roughSum ((p : ℝ) - 1 / 2) y = 0 := by
  unfold roughSum
  apply Finset.sum_eq_zero
  intro m hm
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨h2, hmy⟩, _, hr⟩ := hm
  have hr' := (rough_half_iff p m).1 hr
  have h1 : p ≤ m.minFac := hr' _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  have h3 : m.minFac ≤ m := Nat.minFac_le (by omega)
  have h4 : (m : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).1 hmy
  have h5 : (p : ℝ) ≤ m := by exact_mod_cast le_trans h1 h3
  linarith

/-- **D-form of one exact Buchstab layer**, real levels `0 ≤ T ≤ N`, height `x ≥ 0`:
`ρ_T D_T(x) = ρ_N D_N(x) + ∑_{T<p≤N prime} ν_p D_{p^-}(x/p) + (1/b) ∑_{T<p≤N, x/4<p≤x} 1/p`,
`ν_p = ρ_{p-1}/p`, `ρ_T = ∏_{q ≤ T} (1 - 1/q)`, `p^- = p - 1/2` (cutoff `p - 1`).
The `ν`-sum runs over ALL primes of the window (those with `p^2 > x` have `D = -1`, see `roughSum_zero_half`);
the last sum is the `m' = 1` term (`m = p` itself). -/
theorem s42_Dlayer (T N x : ℝ) (hT : 0 ≤ T) (hTN : T ≤ N) (hx : 0 ≤ x) :
    primeProduct ⌊T⌋₊ * excess T x = primeProduct ⌊N⌋₊ * excess N x
      + ∑ p ∈ (Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime,
          primeProduct (p - 1) / p * excess ((p : ℝ) - 1 / 2) (x / p)
      + (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p := by
  have hN : 0 ≤ N := le_trans hT hTN
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hρT := primeProduct_pos ⌊T⌋₊
  have hρN := primeProduct_pos ⌊N⌋₊
  have hlay := s42_layer T N x hT hTN hx
  have htele := primeProduct_telescope ⌊T⌋₊ ⌊N⌋₊ (Nat.floor_mono hTN)
  set A2 := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x) with hA2
  set A1 := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)) with hA1
  set P := (Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime with hP
  -- termwise
  have hterm : ∀ p ∈ P, primeProduct (p - 1) / p * excess ((p : ℝ) - 1 / 2) (x / p)
      = (1 / Real.log 4) * ((1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (x / p)) - primeProduct (p - 1) / p := by
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have h2 := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hr := primeProduct_pos (p - 1)
    unfold excess
    rw [s42_floor_half p (by omega)]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← htele]
  -- reduce the sum over P of H-terms to A2
  have hsub : A2 ⊆ P := by
    intro p hp
    simp only [hA2, hP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨h2, _⟩, hpp, hTp, hNp, _⟩ := hp
    refine ⟨⟨(Nat.floor_lt hT).2 hTp, Nat.le_floor hNp⟩, hpp⟩
  have hzero : ∀ p ∈ P, p ∉ A2 → (1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (x / p) = 0 := by
    intro p hp hnp
    have hpp := (Finset.mem_filter.1 hp).2
    have h2 := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpm := (Finset.mem_filter.1 hp).1
    rw [Finset.mem_Ioc] at hpm
    have hTp : T < (p : ℝ) := (Nat.floor_lt hT).1 hpm.1
    have hNp : (p : ℝ) ≤ N := by
      have : (p : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast hpm.2
      exact le_trans this (Nat.floor_le hN)
    have hy : x / p < p := by
      by_cases hxp : (p : ℝ) * p ≤ x
      · exfalso
        apply hnp
        simp only [hA2, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨h2, ?_⟩, hpp, hTp, hNp, hxp⟩
        apply Nat.le_floor
        have h2r : (2 : ℝ) ≤ p := by exact_mod_cast h2
        nlinarith
      · rw [div_lt_iff₀ hp0]
        linarith
    rw [roughSum_zero_half p h2 _ hy, mul_zero]
  have hAP := Finset.sum_subset hsub hzero
  rw [← hAP]
  -- assemble
  have e1 : primeProduct ⌊T⌋₊ * excess T x = roughSum T x / Real.log 4 - primeProduct ⌊T⌋₊ := by
    unfold excess; field_simp
  have e2 : primeProduct ⌊N⌋₊ * excess N x = roughSum N x / Real.log 4 - primeProduct ⌊N⌋₊ := by
    unfold excess; field_simp
  rw [e1, e2, hlay]
  have : (∑ p ∈ A2, (1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (x / p)) =
      ∑ p ∈ A2, (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (x / p) := rfl
  rw [this]
  ring

-- The prime product falls when the level grows.
theorem primeProduct_anti (k N : ℕ) (h : k ≤ N) : primeProduct N ≤ primeProduct k := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    rw [primeProduct_succ]
    split_ifs with hp
    · have h0 := primeProduct_pos N
      have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 : 0 < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    · exact ih

-- ===== the cell step of the dynamic program on the grid =====

-- The plain arithmetic of one step of the upper bound.
/-- real-arithmetic core, upper side:  `ρ_N D ≤ ρ_a U + (ρ_a - ρ_N) W`, `ρ_a ≤ R ρ_N`, `W ≥ 0`
and `Ub ≥ 0`, `Ub ≥ R (U + W) - W`  give  `D ≤ Ub`. -/
theorem upper_step_arith {ρa ρN R U W D Ub : ℝ} (hρN : 0 < ρN) (hρa : 0 ≤ ρa) (hR : ρa ≤ R * ρN)
    (hW : 0 ≤ W) (h : ρN * D ≤ ρa * U + (ρa - ρN) * W) (hU0 : 0 ≤ Ub)
    (hUb : R * (U + W) - W ≤ Ub) : D ≤ Ub := by
  by_cases hs : 0 ≤ U + W
  · have h1 : ρa * (U + W) ≤ R * ρN * (U + W) := mul_le_mul_of_nonneg_right hR hs
    have h2 : ρN * D ≤ ρN * (R * (U + W) - W) := by nlinarith
    have h3 : D ≤ R * (U + W) - W := le_of_mul_le_mul_left h2 hρN
    linarith
  · push Not at hs
    have h1 : ρa * (U + W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρa hs.le
    have h2 : ρN * D ≤ 0 := by nlinarith [mul_nonneg hρN.le hW]
    by_contra hc
    push Not at hc
    have : 0 < ρN * D := mul_pos hρN (by linarith)
    linarith

-- The plain arithmetic of one step of the lower bound.
/-- lower side: `ρ_a L - (ρ_a - ρ_N) W' ≤ ρ_N D`, `ρ_a ≤ R ρ_N`, `W' ≥ 0`, `Lb ≤ 0`, `Lb ≤ R (L - W') + W'`
give `Lb ≤ D`. -/
theorem lower_step_arith {ρa ρN R L W' D Lb : ℝ} (hρN : 0 < ρN) (hρa : 0 ≤ ρa) (hR : ρa ≤ R * ρN)
    (hW' : 0 ≤ W') (h : ρa * L - (ρa - ρN) * W' ≤ ρN * D) (hL0 : Lb ≤ 0)
    (hLb : Lb ≤ R * (L - W') + W') : Lb ≤ D := by
  by_cases hs : L - W' ≤ 0
  · have h1 : R * ρN * (L - W') ≤ ρa * (L - W') := mul_le_mul_of_nonpos_right hR hs
    have h2 : ρN * (R * (L - W') + W') ≤ ρN * D := by nlinarith
    have h3 : R * (L - W') + W' ≤ D := le_of_mul_le_mul_left h2 hρN
    linarith
  · push Not at hs
    have h1 : 0 ≤ ρa * (L - W') := mul_nonneg hρa hs.le
    have h2 : 0 ≤ ρN * D := by nlinarith [mul_nonneg hρN.le hW']
    by_contra hc
    push Not at hc
    have : ρN * D < 0 := mul_neg_of_pos_of_neg hρN (by linarith)
    linarith

-- The rough sum is zero when the height is below the next whole number after the level.
/-- `H_T(x) = 0` (so `D_T(x) = -1`) when `x < ⌊T⌋ + 1`: a rough `m ≥ 2` has a prime factor `> T`. -/
theorem roughSum_zero_small (T x : ℝ) (hT : 0 ≤ T) (hx : x < (⌊T⌋₊ : ℝ) + 1) : roughSum T x = 0 := by
  unfold roughSum
  apply Finset.sum_eq_zero
  intro m hm
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm2, hmx⟩, _, hr⟩ := hm
  have hq : (m.minFac).Prime := Nat.minFac_prime (by omega)
  have h1 := hr _ hq (Nat.minFac_dvd m)
  have h2 : ⌊T⌋₊ < m.minFac := (Nat.floor_lt hT).2 h1
  have h3 : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hx1 : 1 ≤ x := (Nat.floor_pos).1 (by omega)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h4 : (m.minFac : ℝ) ≤ x := by
    have : (m.minFac : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h3.trans hmx
    linarith
  have h5 : (m.minFac : ℝ) < (⌊T⌋₊ : ℝ) + 1 := lt_of_le_of_lt h4 hx
  have h6 : m.minFac < ⌊T⌋₊ + 1 := by exact_mod_cast h5
  omega

-- Bounds of the excess at the primes of a block and at its start bound it at any level of the block.
/-- **one block, both sides.**  `a ≤ ⌊M⌋ ≤ b` (naturals), `T = a`, `x ≥ 0`.  If every `D_{p^-}(x/p)`, `a < p ≤ ⌊M⌋` prime, lies in
`[-W, W']` and `L ≤ D_a(x) ≤ U`, then (`m = ρ_a - ρ_M`)
 `ρ_M D_M(x) ≤ ρ_a U + m W` and, if `x ≥ 4 M` (no window primes), `ρ_a L - m W' ≤ ρ_M D_M(x)`. -/
theorem excess_recursion (a : ℕ) (M x W W' L U : ℝ) (haM : (a : ℝ) ≤ M) (hx : 0 ≤ x)
    (hP : ∀ p ∈ (Finset.Ioc a ⌊M⌋₊).filter Nat.Prime,
      -W ≤ excess ((p : ℝ) - 1 / 2) (x / p) ∧ excess ((p : ℝ) - 1 / 2) (x / p) ≤ W')
    (hL : L ≤ excess (a : ℝ) x) (hU : excess (a : ℝ) x ≤ U) :
    primeProduct ⌊M⌋₊ * excess M x ≤ primeProduct a * U + (primeProduct a - primeProduct ⌊M⌋₊) * W ∧
      (4 * M ≤ x → primeProduct a * L - (primeProduct a - primeProduct ⌊M⌋₊) * W' ≤ primeProduct ⌊M⌋₊ * excess M x) := by
  have hid := s42_Dlayer (a : ℝ) M x (Nat.cast_nonneg a) haM hx
  rw [Nat.floor_natCast] at hid
  have hfl : a ≤ ⌊M⌋₊ := by
    have := Nat.floor_mono haM
    rwa [Nat.floor_natCast] at this
  have htele := primeProduct_telescope a ⌊M⌋₊ hfl
  have hρa := primeProduct_pos a
  set P := (Finset.Ioc a ⌊M⌋₊).filter Nat.Prime with hPdef
  set S := ∑ p ∈ P, primeProduct (p - 1) / p * excess ((p : ℝ) - 1 / 2) (x / p) with hS
  set Wd := (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (a : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ M ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p with hWd
  have hmass : ∑ p ∈ P, primeProduct (p - 1) / p = primeProduct a - primeProduct ⌊M⌋₊ := htele.symm
  have hnu : ∀ p ∈ P, 0 ≤ primeProduct (p - 1) / p := by
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have := primeProduct_pos (p - 1)
    positivity
  have hS1 : -(W * (primeProduct a - primeProduct ⌊M⌋₊)) ≤ S := by
    rw [← hmass, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have := (hP p hp).1
    nlinarith [hnu p hp]
  have hS2 : S ≤ W' * (primeProduct a - primeProduct ⌊M⌋₊) := by
    rw [← hmass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have := (hP p hp).2
    nlinarith [hnu p hp]
  have hWd0 : 0 ≤ Wd := by
    rw [hWd]
    have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hDa : primeProduct a * excess (a : ℝ) x ≤ primeProduct a * U := mul_le_mul_of_nonneg_left hU hρa.le
  have hDa' : primeProduct a * L ≤ primeProduct a * excess (a : ℝ) x := mul_le_mul_of_nonneg_left hL hρa.le
  constructor
  · nlinarith
  · intro h4
    have hWd1 : Wd = 0 := by
      rw [hWd]
      have : ((Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (a : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ M ∧ x < 4 * (p : ℝ))) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p _ ⟨_, _, hpM, hxp⟩
        linarith
      rw [this]; simp
    nlinarith

/-- the levels `N_i = ⌊e^{i/2}⌋` (h = 1/2). -/
def l3N (i : ℕ) : ℕ := ⌊Real.exp ((i : ℝ) / 2)⌋₊

/-- the cell invariant: for every level `M ∈ [N_{i-1}, N_i]` and height `y ∈ ((j-1)/2, j/2]`,
`Lt i j ≤ D_M(e^y) ≤ Ut i j`. -/
def L3Inv (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
    Lt i j ≤ excess M (Real.exp y) ∧ excess M (Real.exp y) ≤ Ut i j

/-- the sub-instance of a block: all `D_{p^-}(e^y/p)` for primes `p` of the block `(N_{i-1}, N_i]`, `i + 1 ≤ j`,
lie in the two height cells `j - i`, `j - i + 1` of level cell `i`. -/
theorem l3_sub (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (M y W W' : ℝ)
    (hM : M ≤ (l3N i : ℝ)) (hy1 : ((j : ℝ) - 1) / 2 < y) (hy2 : y ≤ (j : ℝ) / 2)
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W') :
    ∀ p ∈ (Finset.Ioc (l3N (i - 1)) ⌊M⌋₊).filter Nat.Prime,
      -W ≤ excess ((p : ℝ) - 1 / 2) (Real.exp y / p) ∧ excess ((p : ℝ) - 1 / 2) (Real.exp y / p) ≤ W' := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hMb : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM
    rwa [Nat.floor_natCast] at this
  have hpb : p ≤ l3N i := hp2.trans hMb
  -- log p ∈ ((i-1)/2, i/2]
  have hpe : (p : ℝ) ≤ Real.exp ((i : ℝ) / 2) :=
    (Nat.cast_le.2 hpb).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlogp2 : Real.log p ≤ (i : ℝ) / 2 := by
    rw [Real.log_le_iff_le_exp hp0]; exact hpe
  have hi1 : Real.exp (((i - 1 : ℕ) : ℝ) / 2) < p := by
    have h1 := Nat.lt_floor_add_one (Real.exp (((i - 1 : ℕ) : ℝ) / 2))
    have h2 : (l3N (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have h3 : (l3N (i - 1) : ℝ) = (⌊Real.exp (((i - 1 : ℕ) : ℝ) / 2)⌋₊ : ℝ) := rfl
    linarith
  have hlogp1 : ((i : ℝ) - 1) / 2 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp0]
    have : (((i - 1 : ℕ) : ℝ)) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi]; simp
    rw [this] at hi1; exact hi1
  have hz : Real.exp y / p = Real.exp (y - Real.log p) := by
    rw [Real.exp_sub, Real.exp_log hp0]
  rw [hz]
  have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := by rw [Nat.cast_sub hij.le]
  have hz1 : (((j - i : ℕ) : ℝ) - 1) / 2 < y - Real.log p := by rw [hji]; linarith
  have hz2 : y - Real.log p < (((j - i + 1 : ℕ) : ℝ)) / 2 := by push_cast; rw [hji]; linarith
  have hlev1 : (l3N (i - 1) : ℝ) ≤ (p : ℝ) - 1 / 2 := by
    have : (l3N (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    linarith
  have hlev2 : (p : ℝ) - 1 / 2 ≤ (l3N i : ℝ) := by
    have : (p : ℝ) ≤ l3N i := by exact_mod_cast hpb
    linarith
  by_cases hc : y - Real.log p ≤ ((j - i : ℕ) : ℝ) / 2
  · obtain ⟨h1, h2⟩ := hs1 _ _ hlev1 hlev2 hz1 hc
    exact ⟨by linarith, by linarith⟩
  · push Not at hc
    have hz3 : (((j - i + 1 : ℕ) : ℝ) - 1) / 2 < y - Real.log p := by
      push_cast; rw [hji] at hc ⊢; linarith
    obtain ⟨h1, h2⟩ := hs2 _ _ hlev1 hlev2 hz3 hz2.le
    exact ⟨by linarith, by linarith⟩

/-- **the cell step (upper bound)**, `i + 1 ≤ j`, `i ≥ 2`:  from the row `i-1` at the same height cell and the sub-cells of row `i`. -/
theorem l3_cell_up (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (R W W' : ℝ)
    (hR : primeProduct (l3N (i - 1)) ≤ R * primeProduct (l3N i)) (hW : 0 ≤ W)
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W')
    (hprev : L3Inv Lt Ut (i - 1) j)
    (hU0 : 0 ≤ Ut i j) (hU : R * (Ut (i - 1) j + W) - W ≤ Ut i j) :
    ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
      excess M (Real.exp y) ≤ Ut i j := by
  intro M y hM1 hM2 hy1 hy2
  have hP := l3_sub Lt Ut i j (by omega) hij M y W W' hM2 hy1 hy2 hs1 hs2 hW1 hW2 hW1' hW2'
  have hD := hprev (l3N (i - 1) : ℝ) y (by
      have : l3N (i - 1 - 1) ≤ l3N (i - 1) := by
        unfold l3N
        apply Nat.floor_mono
        apply Real.exp_le_exp.2
        have : ((i - 1 - 1 : ℕ) : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      exact_mod_cast this) le_rfl hy1 hy2
  have hcore := (excess_recursion (l3N (i - 1)) M (Real.exp y) W W' _ _ hM1 (Real.exp_pos _).le hP hD.1 hD.2).1
  have hρN : 0 < primeProduct ⌊M⌋₊ := primeProduct_pos _
  have hfl : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM2
    rwa [Nat.floor_natCast] at this
  have hle : primeProduct (l3N i) ≤ primeProduct ⌊M⌋₊ := by
    have hge : l3N (i - 1) ≤ ⌊M⌋₊ := by
      have := Nat.floor_mono hM1
      rwa [Nat.floor_natCast] at this
    exact primeProduct_anti _ _ hfl
  refine upper_step_arith hρN (primeProduct_pos _).le ?_ hW hcore hU0 hU
  have hRpos : 0 ≤ R := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (primeProduct_pos (l3N i))
    have := primeProduct_pos (l3N (i - 1))
    linarith
  calc primeProduct (l3N (i - 1)) ≤ R * primeProduct (l3N i) := hR
    _ ≤ R * primeProduct ⌊M⌋₊ := mul_le_mul_of_nonneg_left hle hRpos

/-- **the cell step (lower bound)**: as `l3_cell_up`, plus the window condition `y - log 4 ≥ t_i` on the whole cell. -/
theorem l3_cell_low (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (R W W' : ℝ)
    (hR : primeProduct (l3N (i - 1)) ≤ R * primeProduct (l3N i)) (hW' : 0 ≤ W')
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W')
    (hprev : L3Inv Lt Ut (i - 1) j)
    (hwin : (i : ℝ) / 2 + Real.log 4 ≤ ((j : ℝ) - 1) / 2)
    (hL0 : Lt i j ≤ 0) (hL : Lt i j ≤ R * (Lt (i - 1) j - W') + W') :
    ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
      Lt i j ≤ excess M (Real.exp y) := by
  intro M y hM1 hM2 hy1 hy2
  have hP := l3_sub Lt Ut i j (by omega) hij M y W W' hM2 hy1 hy2 hs1 hs2 hW1 hW2 hW1' hW2'
  have hD := hprev (l3N (i - 1) : ℝ) y (by
      have : l3N (i - 1 - 1) ≤ l3N (i - 1) := by
        unfold l3N
        apply Nat.floor_mono
        apply Real.exp_le_exp.2
        have : ((i - 1 - 1 : ℕ) : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      exact_mod_cast this) le_rfl hy1 hy2
  have hcore := (excess_recursion (l3N (i - 1)) M (Real.exp y) W W' _ _ hM1 (Real.exp_pos _).le hP hD.1 hD.2).2
  have h4 : 4 * M ≤ Real.exp y := by
    have h1 : M ≤ Real.exp ((i : ℝ) / 2) :=
      hM2.trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : Real.exp ((i : ℝ) / 2 + Real.log 4) ≤ Real.exp y :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h2
    linarith
  have hρN : 0 < primeProduct ⌊M⌋₊ := primeProduct_pos _
  have hfl : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM2
    rwa [Nat.floor_natCast] at this
  have hle : primeProduct (l3N i) ≤ primeProduct ⌊M⌋₊ := primeProduct_anti _ _ hfl
  refine lower_step_arith hρN (primeProduct_pos _).le ?_ hW' (hcore h4) hL0 hL
  have hRpos : 0 ≤ R := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (primeProduct_pos (l3N i))
    have := primeProduct_pos (l3N (i - 1))
    linarith
  calc primeProduct (l3N (i - 1)) ≤ R * primeProduct (l3N i) := hR
    _ ≤ R * primeProduct ⌊M⌋₊ := mul_le_mul_of_nonneg_left hle hRpos

end
end WayTwoBuchstab
section WayTwoBuchstab
open Finset

noncomputable section
open Classical

-- ===== the harmonic block =====

/-- `A M = ∑_{n ≤ M} 1/n`. -/
def l3A : ℕ → ℝ
  | 0 => 0
  | n + 1 => l3A n + 1 / ((n : ℝ) + 1)

theorem l3A_eq (M : ℕ) : l3A M = ∑ n ∈ Finset.Ioc 0 M, (1 : ℝ) / n := by
  induction M with
  | zero => simp [l3A]
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ← ih]
    simp [l3A]

theorem l3A_Ioc (m M : ℕ) (h : m ≤ M) :
    ∑ n ∈ Finset.Ioc m M, (1 : ℝ) / n = l3A M - l3A m := by
  rw [l3A_eq, l3A_eq, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) h]
  ring

/-- `e_n = A_n - log n` and its increments: `1/M - 1/m <= e_M - e_m <= 0` for `1 <= m <= M`. -/
theorem l3_e_bound (m M : ℕ) (hm : 1 ≤ m) (h : m ≤ M) :
    1 / (M : ℝ) - 1 / m ≤ (l3A M - Real.log M) - (l3A m - Real.log m) ∧
      (l3A M - Real.log M) - (l3A m - Real.log m) ≤ 0 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hl : Real.log ((M : ℝ) + 1) = Real.log M + Real.log (((M : ℝ) + 1) / M) := by
      rw [← Real.log_mul hM0.ne' (by positivity)]
      congr 1; field_simp
    have h1 : Real.log (((M : ℝ) + 1) / M) ≤ ((M : ℝ) + 1) / M - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 - (((M : ℝ) + 1) / M)⁻¹ ≤ Real.log (((M : ℝ) + 1) / M) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    have e1 : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    have e2 : 1 - (((M : ℝ) + 1) / M)⁻¹ = 1 / ((M : ℝ) + 1) := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have hA : l3A (M + 1) = l3A M + 1 / ((M : ℝ) + 1) := rfl
    push_cast
    rw [hA, hl]
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> linarith

/-- the base case: `|A_M - A_{M/4} - log 4| <= 4/(M+1)`. -/
theorem l3_base_harm (M : ℕ) : |l3A M - l3A (M / 4) - Real.log 4| ≤ 4 / ((M : ℝ) + 1) := by
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  by_cases hM : M < 16
  · rw [hl4]
    interval_cases M <;> (rw [abs_le]; simp only [l3A, Nat.reduceDiv]; constructor <;> norm_num <;> linarith)
  · push Not at hM
    set m := M / 4 with hmdef
    have hm4 : 4 ≤ m := by omega
    have hmM : 4 * m ≤ M := by omega
    have hMm : M < 4 * m + 4 := by omega
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have hmM' : 4 * (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hMm' : (M : ℝ) < 4 * m + 4 := by exact_mod_cast hMm
    obtain ⟨h1, h2⟩ := l3_e_bound m M (by omega) (by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have hM0 : (0 : ℝ) < M := by linarith
    have hlg : Real.log M = Real.log 4 + Real.log m + Real.log ((M : ℝ) / (4 * m)) := by
      rw [← Real.log_mul (by norm_num) hm0.ne', ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hv1 : 0 ≤ Real.log ((M : ℝ) / (4 * m)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hv2 : Real.log ((M : ℝ) / (4 * m)) ≤ ((M : ℝ) - 4 * m) / (4 * m) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / (4 * m) by positivity)
      have e : (M : ℝ) / (4 * m) - 1 = ((M : ℝ) - 4 * m) / (4 * m) := by field_simp
      linarith
    have hMm3 : (M : ℝ) ≤ 4 * m + 3 := by exact_mod_cast (by omega : M ≤ 4 * m + 3)
    have hj0 : 0 ≤ (M : ℝ) - 4 * m := by linarith
    have hj3 : 0 ≤ 4 * (m : ℝ) + 3 - M := by linarith
    have hup : ((M : ℝ) - 4 * m) / (4 * m) ≤ 4 / ((M : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hj0 (show (0 : ℝ) ≤ M + 1 by linarith), mul_nonneg hj3 (show (0 : ℝ) ≤ M + 1 by linarith)]
    have hlow : 1 / (m : ℝ) - 1 / M ≤ 4 / ((M : ℝ) + 1) := by
      rw [div_sub_div _ _ hm0.ne' hM0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hj0 hj3, mul_nonneg (show (0 : ℝ) ≤ 3 * m + 4 by linarith) hj3,
        mul_nonneg (show (0 : ℝ) ≤ m by linarith) (show (0 : ℝ) ≤ m - 4 by linarith)]
    rw [abs_le]
    constructor <;> linarith

-- ===== the sieved block =====

-- The sum of reciprocals over the window up to R of the numbers with no prime of a given set.
/-- `H_S(R) = ∑_{R/4 < m ≤ R, no prime of S divides m} 1/m` (natural-number form of `H`). -/
def sievedSum (S : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m), (1 : ℝ) / m

theorem l3HS_empty (R : ℕ) : sievedSum ∅ R = l3A R - l3A (R / 4) := by
  unfold sievedSum
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true]
  exact l3A_Ioc _ _ (Nat.div_le_self _ _)

/-- one prime: `H_{S ∪ {q}}(R) = H_S(R) - (1/q) H_S(R/q)` (`q` prime, coprime to the primes of `S`). -/
theorem l3HS_insert (S : Finset ℕ) (q : ℕ) (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime) (hqS : q ∉ S) (R : ℕ) :
    sievedSum (insert q S) R = sievedSum S R - (1 / (q : ℝ)) * sievedSum S (R / q) := by
  have hq0 : 0 < q := hq.pos
  unfold sievedSum
  set F := (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m) with hF
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun m : ℕ => q ∣ m) (fun m => (1 : ℝ) / m)
  have e1 : (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ insert q S, ¬ p ∣ m)
      = F.filter (fun m => ¬ q ∣ m) := by
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have e2 : F.filter (fun m => q ∣ m) = ((Finset.Ioc (R / q / 4) (R / q)).filter
      (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m)).image (fun n => q * n) := by
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨n, rfl⟩⟩
      refine ⟨n, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hq0]
        have : n * 4 * q = q * n * 4 := by ring
        omega
      · rw [Nat.le_div_iff_mul_le hq0]; linarith
      · intro p hp hpn
        exact h3 p hp (Dvd.dvd.mul_left hpn q)
    · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right q n⟩
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hq0] at h1
        have : n * 4 * q = q * n * 4 := by ring
        omega
      · rw [Nat.le_div_iff_mul_le hq0] at h2; linarith
      · intro p hp hpn
        have hpp := hS p hp
        rcases (Nat.Prime.dvd_mul hpp).1 hpn with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hpp hq).1 h
          exact hqS (this ▸ hp)
        · exact h3 p hp h
  rw [e1]
  rw [e2, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq0 h)] at hsplit
  have e3 : ∑ n ∈ (Finset.Ioc (R / q / 4) (R / q)).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m),
      (1 : ℝ) / ((q * n : ℕ) : ℝ)
      = (1 / (q : ℝ)) * ∑ n ∈ (Finset.Ioc (R / q / 4) (R / q)).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m),
          (1 : ℝ) / n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [one_div_mul_one_div]
  rw [e3] at hsplit
  linarith

-- The sieved sum differs from its main term by an error that depends only on the set and R.
theorem sievedSum_error (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (R : ℕ) :
    |sievedSum S R - Real.log 4 * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [l3HS_empty]; simpa using l3_base_harm R
  | insert q S hqS ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hS q (Finset.mem_insert_self _ _)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    rw [l3HS_insert S q hq hS' hqS R, Finset.prod_insert hqS, Finset.card_insert_of_notMem hqS]
    have h1 := ih hS' R
    have h2 := ih hS' (R / q)
    set P := ∏ p ∈ S, (1 - 1 / (p : ℝ))
    have hRq : ((R : ℝ) + 1) ≤ q * ((R / q : ℕ) + 1 : ℝ) := by
      have : R + 1 ≤ q * (R / q + 1) := by
        have := Nat.lt_mul_div_succ R hq.pos
        omega
      exact_mod_cast this
    have h3 : 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1))) ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by
      have hp2 : (0 : ℝ) < 2 ^ S.card := by positivity
      have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      have hRq1 : (0 : ℝ) < ((R / q : ℕ) : ℝ) + 1 := by positivity
      have : 1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1)) ≤ 4 / ((R : ℝ) + 1) := by
        have e : 1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1)) = 4 / (q * (((R / q : ℕ) : ℝ) + 1)) := by
          field_simp
        rw [e, div_le_div_iff₀ (by positivity) hR1]
        nlinarith
      calc 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1)))
          = 2 ^ S.card * (1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hp2.le
    have e : sievedSum S R - 1 / (q : ℝ) * sievedSum S (R / q) - Real.log 4 * ((1 - 1 / (q : ℝ)) * P)
        = (sievedSum S R - Real.log 4 * P) - 1 / (q : ℝ) * (sievedSum S (R / q) - Real.log 4 * P) := by ring
    rw [e, pow_succ]
    calc _ ≤ |sievedSum S R - Real.log 4 * P| + |1 / (q : ℝ) * (sievedSum S (R / q) - Real.log 4 * P)| :=
          abs_sub _ _
      _ ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) + 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1))) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))]
          gcongr
      _ ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) + 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by linarith
      _ = _ := by ring

-- ===== H = H_S =====

-- The rough sum is the sieved sum over all primes up to the level.
theorem roughSum_eq_sieved (T x : ℝ) (hT : 0 ≤ T) (hx : 4 ≤ x) :
    roughSum T x = sievedSum ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) ⌊x⌋₊ := by
  unfold roughSum sievedSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  have hR4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_range]
  have hlt : x < 4 * (m : ℝ) ↔ ⌊x⌋₊ / 4 < m := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num), mul_comm m 4, Nat.floor_lt (by linarith)]
    push_cast
    exact Iff.rfl
  have hr : rough T m ↔ ∀ p, (p < ⌊T⌋₊ + 1 ∧ p.Prime) → ¬ p ∣ m := by
    unfold rough
    constructor
    · intro h p ⟨hp1, hp2⟩ hd
      have := h p hp2 hd
      have := (Nat.floor_lt hT).2 this
      omega
    · intro h p hp hd
      by_contra hcon
      push Not at hcon
      apply h p ⟨?_, hp⟩ hd
      have := Nat.le_floor hcon
      omega
  rw [hlt, hr]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    exact ⟨⟨h4, h3⟩, h5⟩
  · rintro ⟨⟨h4, h3⟩, h5⟩
    exact ⟨⟨by omega, h3⟩, h4, h5⟩

/-- **Legendre bound, exact level.** `T ≥ 0`, `x ≥ 4`, `k = π(⌊T⌋)`:  `|D_T(x)| ≤ 4 · 2^k / (x · b · ρ_⌊T⌋)`. -/
theorem l3_base_exact (T x : ℝ) (hT : 0 ≤ T) (hx : 4 ≤ x) :
    |excess T x| ≤ 4 * 2 ^ (Nat.primeCounting ⌊T⌋₊) / (x * Real.log 4 * primeProduct ⌊T⌋₊) := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hρ := primeProduct_pos ⌊T⌋₊
  have hx0 : 0 < x := by linarith
  set S := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hcard : S.card = Nat.primeCounting ⌊T⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hprod : ∏ p ∈ S, (1 - 1 / (p : ℝ)) = primeProduct ⌊T⌋₊ := rfl
  have herr := sievedSum_error S hSp ⌊x⌋₊
  rw [← roughSum_eq_sieved T x hT hx, hprod, hcard] at herr
  have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hDg : excess T x = (roughSum T x - Real.log 4 * primeProduct ⌊T⌋₊) / (Real.log 4 * primeProduct ⌊T⌋₊) := by
    unfold excess; field_simp
  rw [hDg, abs_div, abs_of_pos (by positivity : 0 < Real.log 4 * primeProduct ⌊T⌋₊)]
  have h4 : (2 : ℝ) ^ Nat.primeCounting ⌊T⌋₊ * (4 / ((⌊x⌋₊ : ℝ) + 1)) ≤ 2 ^ Nat.primeCounting ⌊T⌋₊ * (4 / x) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hx0 hfl.le
  calc _ ≤ 2 ^ Nat.primeCounting ⌊T⌋₊ * (4 / x) / (Real.log 4 * primeProduct ⌊T⌋₊) := by
        apply div_le_div_of_nonneg_right (herr.trans h4) (by positivity)
    _ = _ := by field_simp

-- For a small level the excess is small at large heights, by the sieve of Legendre.
/-- **The Legendre base lemma.** `N0 = ⌊e^3⌋ = 20` (k = π(N0) = 8, 2^8 divisors) or any level `N0`:
for `0 ≤ T ≤ N0`, `x ≥ 4`:  `|D_T(x)| ≤ 4 · 2^{π(N0)} / (x · log 4 · ρ_{N0})`. -/
theorem excess_small_level (N0 : ℕ) (T x : ℝ) (hT0 : 0 ≤ T) (hT : T ≤ N0) (hx : 4 ≤ x) :
    |excess T x| ≤ 4 * 2 ^ (Nat.primeCounting N0) / (x * Real.log 4 * primeProduct N0) := by
  refine (l3_base_exact T x hT0 hx).trans ?_
  have hk : ⌊T⌋₊ ≤ N0 := Nat.floor_le_of_le hT
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := by linarith
  have h1 := primeProduct_anti _ _ hk
  have h2 := primeProduct_pos N0
  have h3 : (2 : ℝ) ^ Nat.primeCounting ⌊T⌋₊ ≤ 2 ^ Nat.primeCounting N0 :=
    pow_le_pow_right₀ (by norm_num) (Nat.monotone_primeCounting hk)
  apply div_le_div₀ (by positivity) (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- the number of divisors at the `e^3` level: `⌊e^3⌋ = 20`, `π(20) = 8`. -/
def l3_pi20 : Nat.primeCounting 20 = 8 := by decide +kernel

end
end WayTwoBuchstab
end

section -- PrimeSumWindow
-- A bound for the sum of reciprocals of the primes in a window, turned into a ratio of prime products.

/-!
# From a prime sum to a ratio of the weights
A sum of `1/p` over a window is bounded by a von Mangoldt sum, and a bound for such a sum of `1/p` bounds the ratio `ρ_a / ρ_b`
of the products `∏ (1 - 1/p)` (`primeProduct` of BuchstabRecursion). Used by GridPrimeRatio and GridDiagonalCells.
`prime_sum_window` puts the Mertens window bound in: the form that the geometric grid reads.
-/

open Finset

/-- The sum of `1/p` over the primes in `(x, y]` is at most the sum of `Λ n / n` over the same window, divided by `log x`
(for `1 < x`). It turns a bound for von Mangoldt sums into a bound for prime sums. -/
theorem prime_sum_le_window {x y : ℝ} (hx : 1 < x) :
    ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, (1 : ℝ) / p ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_Ioc.1 hn
  have hxn : x < n := by
    have := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
    linarith
  split_ifs with hp
  · have hn0 : (0 : ℝ) < n := by linarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlog : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) hxn.le
    rw [div_div, div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  · exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)) hlx.le

-- An upper bound for the sum of reciprocals of the primes in a window from 100000 on.
/-- The sum of `1/p` over the primes in a window `(x, y]` with `10^5 ≤ x`, with no von Mangoldt sum left: at most
`(1.0105628 log (y/x) + .020786 + 1103 (3 + 2 log x)/x) / log x`. The last term is large at low levels. -/
theorem prime_sum_window {x y : ℝ} (hx : 100000 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, (1 : ℝ) / p ≤
      (10105628 / 10000000 * Real.log (y / x) + 20786 / 1000000 + 1103 * (3 + 2 * Real.log x) / x) /
        Real.log x := by
  have hx1 : 1 < x := by linarith
  exact (prime_sum_le_window hx1).trans (div_le_div_of_nonneg_right
    (MertensWindow.window_upper hx1.le hxy) (Real.log_pos hx1).le)

-- The prime product up to b is the one up to a times the factors of the primes between.
/-- `ρ_b = ρ_a ∏_{a < p ≤ b} (1 - 1/p)`. -/
theorem primeProduct_split (a b : ℕ) (hab : a ≤ b) :
    primeProduct b = primeProduct a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [primeProduct_succ, ih]
    have : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.filter_insert]
    by_cases h : (b + 1).Prime
    · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]; push_cast; ring
    · rw [if_neg h, if_neg h]

/-- one prime: `1 ≤ exp(1/(p-1)) (1 - 1/p)` (from `1 + u ≤ e^u`). -/
theorem l3r_factor (p : ℕ) (hp : 2 ≤ p) : 1 ≤ Real.exp (1 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) := by
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have h := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
  have hid : (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) = 1 := by
    field_simp; ring
  have hnn : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one h0]; linarith
  calc (1 : ℝ) = (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hnn

/-- `1/(p-1) ≤ (1 + 1/n)/p` for `p - 1 ≥ n ≥ 1`. -/
theorem l3r_inv (p n : ℕ) (hn : 1 ≤ n) (hnp : n + 1 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have e1 : 1 / ((p : ℝ) - 1) = (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by
    field_simp; ring
  have e2 : 1 / ((p : ℝ) - 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn0 (by linarith)
  rw [e1]
  have : (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ≤ (1 / (p : ℝ)) * (1 + 1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

-- A bound for the prime reciprocals between two levels bounds the ratio of their prime products.
/-- THE GENERIC RATIO BOUND: if `∑_{a < p ≤ b} 1/p ≤ S` and `n ≤ a`, `1 ≤ n`, then `ρ_a ≤ exp((1+1/n) S) ρ_b`. -/
theorem primeProduct_ratio_le (a b n : ℕ) (hab : a ≤ b) (hn : 1 ≤ n) (hna : n ≤ a) (S : ℝ)
    (hS : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤ S) :
    primeProduct a ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * primeProduct b := by
  set F := (Finset.Ioc a b).filter Nat.Prime with hF
  have hmem : ∀ p ∈ F, 2 ≤ p ∧ n + 1 ≤ p := by
    intro p hp
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.two_le, by omega⟩
  have hprod : 1 ≤ Real.exp (∑ p ∈ F, 1 / ((p : ℝ) - 1)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod (fun p hp => l3r_factor p (hmem p hp).1)
  have hsig : ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * S := by
    calc ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ F, (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => l3r_inv p n hn (hmem p hp).2)
      _ = (1 + 1 / (n : ℝ)) * ∑ p ∈ F, (1 : ℝ) / p := by rw [Finset.mul_sum]
      _ ≤ (1 + 1 / (n : ℝ)) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have hE := Real.exp_le_exp.2 hsig
  have hP : 0 ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hq : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).1
    have h0 : (0 : ℝ) < p := by linarith
    rw [sub_nonneg, div_le_one h0]; linarith
  have hr := primeProduct_pos a
  rw [primeProduct_split a b hab]
  have h2 : 1 ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) :=
    hprod.trans (mul_le_mul_of_nonneg_right hE hP)
  nlinarith
end

section -- GridDiagonalCells
-- The nodes of a second geometric grid and the bound 3/2 on its diagonal cells.

/-!
# Diagonal cells of the geometric grid
The geometric grid `t_i`, and `DiagonalCells.diagonal_cells_bound`: the bound `3/2` on the cells `(i, i)`, `i ≥ 41`.
-/

/-! ## The geometric grid -/
section Grid
noncomputable section

-- The ratio 51/50 of the geometric grid.
/-- the ratio of the geometric grid: `q = 51/50`. -/
def gridQ : ℝ := 51 / 50

-- The time of node i of the geometric grid, which is 20 at node 40.
/-- the level nodes `t_i = 20 q^(i-40)` (`t_40 = 20`; for `i ≤ 40` the value is `20`, only `i ≥ 40` is used). -/
def nodeTime (i : ℕ) : ℝ := 20 * gridQ ^ (i - 40)

-- The level of node i: the whole part of the exponential of its time.
/-- the integer levels `N_i = ⌊e^{t_i}⌋`. -/
def nodeLevel (i : ℕ) : ℕ := ⌊Real.exp (nodeTime i)⌋₊

-- The grid ratio is above 1.
lemma gridQ_gt_one : 1 < gridQ := by unfold gridQ; norm_num
-- The grid ratio is positive.
lemma gridQ_pos : 0 < gridQ := by unfold gridQ; norm_num

lemma gτ_ge (i : ℕ) : 20 ≤ nodeTime i := by
  unfold nodeTime
  have := one_le_pow₀ (n := i - 40) gridQ_gt_one.le
  linarith

lemma gτ_pred (i : ℕ) (hi : 41 ≤ i) : nodeTime i = gridQ * nodeTime (i - 1) := by
  unfold nodeTime
  rw [show i - 40 = (i - 1 - 40) + 1 by omega, pow_succ]; ring

-- Log 4 is below 1.3863, the width of the window of one cell.
/-- `log 4 < 1.3863`: the width of the window of one cell. -/
lemma log_four_below : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; linarith

end
end Grid

namespace DiagonalCells

/-! ## The diagonal cells (i,i), rows i ≥ 41 -/

section L3DiagNew
open Finset

/-- From `t = 20` on, the last term of the window bound is small: `1103 (3 + 2 t)/e^t ≤ 1/10^4`
(`e^t ≥ e^20 (t - 19)`). -/
lemma window_tail_small (t : ℝ) (ht : 20 ≤ t) : 1103 * (3 + 2 * t) / Real.exp t ≤ 1 / 10000 := by
  have h := Real.add_one_le_exp (t - 20)
  have e : Real.exp t = Real.exp 20 * Real.exp (t - 20) := by rw [← Real.exp_add]; ring_nf
  rw [div_le_iff₀ (Real.exp_pos t), e]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos 20).le, WayTwoMertensBridge.exp_twenty_ge]

/-- **EXACT DEFICIT for wide blocks** (`prime_sum_window` at level `t ≥ 20`, width `h ≥ 0`):
`∑_{e^t < p ≤ e^{t+h}} 1/p ≤ κ · log 4 · ρ_{⌊e^{t+h}⌋}` with `κ = (1.011 h + .021)(t + h)/(.77077 t)`. -/
theorem diag_block_kappa (t h : ℝ) (ht : 20 ≤ t) (h0 : 0 ≤ h) :
    ∑ p ∈ Ioc ⌊Real.exp t⌋₊ ⌊Real.exp (t + h)⌋₊ with p.Prime, (1 : ℝ) / p ≤
      ((1011 / 1000 * h + 21 / 1000) * (t + h) / ((77077 / 100000) * t)) *
        (Real.log 4 * primeProduct ⌊Real.exp (t + h)⌋₊) := by
  have hxe : (100000 : ℝ) ≤ Real.exp t :=
    (WayTwoMertensBridge.exp_twenty_ge.trans (Real.exp_le_exp.2 ht)).trans' (by norm_num)
  have hg := prime_sum_window hxe (Real.exp_le_exp.2 (show t ≤ t + h by linarith))
  rw [← Real.exp_sub, Real.log_exp, Real.log_exp, add_sub_cancel_left] at hg
  have hrho : (77077 / 100000 : ℝ) / (t + h) ≤ Real.log 4 * primeProduct ⌊Real.exp (t + h)⌋₊ :=
    LibraryBridge.mertensProduct_lower (t + h) (by linarith)
  have ht0 : 0 < t := by linarith
  have hth : 0 < t + h := by linarith
  have : (1011 / 1000 * h + 21 / 1000) / t ≤
      ((1011 / 1000 * h + 21 / 1000) * (t + h) / ((77077 / 100000) * t)) * ((77077 / 100000) / (t + h)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ ht0 (by positivity)]
    nlinarith [mul_pos ht0 hth]
  exact hg.trans ((div_le_div_of_nonneg_right (by linarith [window_tail_small t ht]) ht0.le).trans
    (this.trans (mul_le_mul_of_nonneg_left hrho (by positivity))))

end L3DiagNew

/-!
## The diagonal cell
On `y ≤ t_i`, `M ∈ [N_{i-1}, N_i]`, `i ≥ 41`: `excess M (e^y) ≤ 3/2`. A rough `m ≤ e^y` with `e^y < 4m` is a prime above `e^{t_{i-1}}`,
so `H` is at most the sum of `1/p` over a block of width at most `log 4`, which `diag_block_kappa` bounds.
-/

section L3GeoDiagNew
open Finset
noncomputable section
open Classical

lemma kappa_le (t0 h : ℝ) (ht : 20 ≤ t0) (h0 : 0 ≤ h) (h1 : h ≤ 1.3863) :
    (1011 / 1000 * h + 21 / 1000) * (t0 + h) / ((77077 / 100000) * t0) ≤ 5 / 2 := by
  have ht0 : 0 < t0 := by linarith
  rw [div_le_iff₀ (by positivity)]
  norm_num at h1 ⊢
  nlinarith

/-- `H` is at most the sum of `1/p` over the primes from `e^t0` to `e^y`: a rough `m` with `e^y < 4m` that is not prime has a prime
factor above `e^τ'` and so is at least `e^(2τ')`, which is at least `e^y`; `ht0` says every prime of the block is above `e^t0`. -/
lemma diag_sub (τ' τ t0 y M : ℝ) (hM1 : (⌊Real.exp τ'⌋₊ : ℝ) ≤ M) (hτ : τ ≤ 2 * τ') (hy : y ≤ τ)
    (ht0 : ∀ m : ℝ, Real.exp τ' < m → Real.exp (y - Real.log 4) < m → Real.exp t0 < m) :
    roughSum M (Real.exp y) ≤ ∑ p ∈ Ioc ⌊Real.exp t0⌋₊ ⌊Real.exp y⌋₊ with p.Prime, (1 : ℝ) / p := by
  unfold roughSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmx⟩, hx4, hr⟩ := hm
    have hmy : (m : ℝ) ≤ Real.exp y :=
      calc (m : ℝ) ≤ (⌊Real.exp y⌋₊ : ℝ) := by exact_mod_cast hmx
        _ ≤ Real.exp y := Nat.floor_le (Real.exp_pos _).le
    have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqM : M < (m.minFac : ℝ) := hr _ hq (Nat.minFac_dvd m)
    have hqe : Real.exp τ' < (m.minFac : ℝ) := by
      have h1 : Real.exp τ' < (⌊Real.exp τ'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ⌊Real.exp τ'⌋₊ < m.minFac := by exact_mod_cast lt_of_le_of_lt hM1 hqM
      have h3 : (⌊Real.exp τ'⌋₊ : ℝ) + 1 ≤ m.minFac := by exact_mod_cast h2
      linarith
    have hmq : m.minFac ≤ m := Nat.minFac_le (by omega)
    have hmp : m.minFac = m := by
      by_contra hne
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) fun hp => hne (Nat.Prime.minFac_eq hp)
      have h3 : ((m.minFac : ℝ)) ^ 2 ≤ m := by exact_mod_cast hsq
      have h5 : Real.exp τ ≤ Real.exp τ' ^ 2 := by
        rw [sq, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h6 : Real.exp τ' ^ 2 < (m.minFac : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hqe (Real.exp_pos _).le (by norm_num)
      linarith [Real.exp_le_exp.2 hy]
    rw [hmp] at hqe hq
    have hm4 : Real.exp (y - Real.log 4) < (m : ℝ) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), div_lt_iff₀ (by norm_num)]
      linarith
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).2 (ht0 _ hqe hm4), hmx⟩, hq⟩
  · intro m _ _; positivity

/-- `D ≤ 3/2` once `H` is at most `5/2` of `log 4 ρ`. -/
lemma dg_of_H (M x : ℝ) (h : roughSum M x ≤ 5 / 2 * (Real.log 4 * primeProduct ⌊M⌋₊)) : excess M x ≤ 3 / 2 := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have := primeProduct_pos ⌊M⌋₊
  unfold excess
  have : roughSum M x / (Real.log 4 * primeProduct ⌊M⌋₊) ≤ 5 / 2 := (div_le_iff₀ (by positivity)).2 h
  linarith

-- The excess is at most 3/2 on every diagonal cell from node 41 on.
/-- The diagonal cells `y ≤ t_i`, `M ∈ [N_{i-1}, N_i]`, `i ≥ 41`: `D_M(e^y) ≤ 3/2`. -/
theorem diagonal_cells_bound (i : ℕ) (hi : 41 ≤ i) (M y : ℝ) (hM1 : (nodeLevel (i - 1) : ℝ) ≤ M) (hM2 : M ≤ (nodeLevel i : ℝ))
    (hy2 : y ≤ nodeTime i) : excess M (Real.exp y) ≤ 3 / 2 := by
  have hgq := gridQ_pos
  have hτ1 : 20 ≤ nodeTime (i - 1) := gτ_ge _
  have hτi : nodeTime i = gridQ * nodeTime (i - 1) := gτ_pred i hi
  have hgq2 : gridQ ≤ 2 := by unfold gridQ; norm_num
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM1
  have hlog4 := log_four_below
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases hz : Real.exp y < (⌊M⌋₊ : ℝ) + 1
  · unfold excess
    rw [roughSum_zero_small M _ hM0 hz]
    norm_num
  push Not at hz
  have hfl : ⌊M⌋₊ ≤ ⌊Real.exp y⌋₊ := Nat.le_floor (by linarith [Nat.floor_le hM0])
  set t0 : ℝ := max 20 (y - Real.log 4) with ht0def
  have ht0 : 20 ≤ t0 := le_max_left _ _
  have ht0y : y - Real.log 4 ≤ t0 := le_max_right _ _
  have hh0 : 0 ≤ y - t0 := by
    have : 20 ≤ y := by
      have : (⌊M⌋₊ : ℝ) + 1 ≤ Real.exp y := hz
      by_contra hlt
      push Not at hlt
      have e1 : Real.exp y < Real.exp 20 := Real.exp_lt_exp.2 hlt
      have hN : Real.exp (nodeTime (i - 1)) < (nodeLevel (i - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hNM : (nodeLevel (i - 1) : ℝ) ≤ (⌊M⌋₊ : ℝ) := by
        exact_mod_cast Nat.le_floor hM1
      have : Real.exp 20 ≤ Real.exp (nodeTime (i - 1)) := Real.exp_le_exp.2 hτ1
      linarith
    rcases le_total 20 (y - Real.log 4) with h | h
    · rw [ht0def, max_eq_right h]; linarith
    · rw [ht0def, max_eq_left h]; linarith
  have hh1 : y - t0 ≤ 1.3863 := by linarith
  have hsub := diag_sub (nodeTime (i - 1)) (nodeTime i) t0 y M hM1 (by rw [hτi]; nlinarith) hy2 fun m h1 h2 => by
    rcases le_total 20 (y - Real.log 4) with h | h
    · rw [ht0def, max_eq_right h]; exact h2
    · rw [ht0def, max_eq_left h]; exact lt_of_le_of_lt (Real.exp_le_exp.2 hτ1) h1
  have hk := diag_block_kappa t0 (y - t0) ht0 hh0
  rw [add_sub_cancel] at hk
  have hκ := kappa_le t0 (y - t0) ht0 hh0 hh1
  rw [add_sub_cancel] at hκ
  have hρ : primeProduct ⌊Real.exp y⌋₊ ≤ primeProduct ⌊M⌋₊ := primeProduct_anti _ _ hfl
  have hpos := primeProduct_pos ⌊M⌋₊
  have hpos2 := primeProduct_pos ⌊Real.exp y⌋₊
  have hA : 0 ≤ Real.log 4 * primeProduct ⌊Real.exp y⌋₊ := by positivity
  refine dg_of_H M _ ?_
  have h1 := hsub.trans hk
  have h2 := mul_le_mul_of_nonneg_right hκ hA
  have h3 : (5 / 2 : ℝ) * (Real.log 4 * primeProduct ⌊Real.exp y⌋₊) ≤ 5 / 2 * (Real.log 4 * primeProduct ⌊M⌋₊) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ hb.le) (by norm_num)
  exact le_trans (le_trans h1 h2) h3

/-- The primes in `(T, N]` have `∑ 1/p ≤ R - 1` when `ρ_T ≤ R ρ_N`. -/
lemma block_le_ratio (T N : ℕ) (h : T ≤ N) (R : ℝ) (hR : primeProduct T ≤ R * primeProduct N) :
    ∑ p ∈ Ioc T N with p.Prime, (1 : ℝ) / p ≤ R - 1 := by
  have hN := primeProduct_pos N
  have h1 : (∑ p ∈ Ioc T N with p.Prime, (1 : ℝ) / p) * primeProduct N ≤ primeProduct T - primeProduct N := by
    rw [primeProduct_telescope T N h, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have := primeProduct_anti (p - 1) N (by simp only [Finset.mem_filter, Finset.mem_Ioc] at hp; omega)
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) hN

/-- The ratio chain: if `c ≤ ρ_{N 0}` and `ρ_{N b} ≤ R (b+1) ρ_{N (b+1)}` for `b < k`, then `c ≤ (∏ R) ρ_{N k}`. -/
lemma rho_chain (N : ℕ → ℕ) (R : ℕ → ℝ) (c : ℝ) (h0 : c ≤ primeProduct (N 0)) (hp : ∀ b, 0 ≤ R b) (k : ℕ)
    (hR : ∀ b < k, primeProduct (N b) ≤ R (b + 1) * primeProduct (N (b + 1))) :
    c ≤ (∏ b ∈ range k, R (b + 1)) * primeProduct (N k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    refine (ih fun b hb => hR b (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (hR k (by omega)) (Finset.prod_nonneg fun b _ => hp _)

-- The diagonal cell bound below time 20, from the ratios of the rows before.
/-- **Cell 0 below level 20.** For a grid of times `τ` with `τ (k+1) ≤ 2 τ k`, levels `⌊e^(τ b)⌋`, and ratios
`ρ_{N b} ≤ R (b+1) ρ_{N (b+1)}` for `b ≤ k`: if `c ≤ ρ_{N 0}` and `(R (k+1) - 1) ∏ R ≤ 3.465 c`, then `D ≤ 3/2` for
`N_k ≤ M ≤ N_{k+1}`, `y ≤ τ (k+1)`. -/
theorem cell_zero_low (τ R : ℕ → ℝ) (c : ℝ) (k : ℕ) (hτ : τ (k + 1) ≤ 2 * τ k)
    (h0 : c ≤ primeProduct ⌊Real.exp (τ 0)⌋₊) (hp : ∀ b, 0 < R b)
    (hR : ∀ b ≤ k, primeProduct ⌊Real.exp (τ b)⌋₊ ≤ R (b + 1) * primeProduct ⌊Real.exp (τ (b + 1))⌋₊)
    (hnum : (R (k + 1) - 1) * ∏ b ∈ range (k + 1), R (b + 1) ≤ 3.465 * c) (M y : ℝ)
    (hM1 : (⌊Real.exp (τ k)⌋₊ : ℝ) ≤ M) (hM2 : M ≤ (⌊Real.exp (τ (k + 1))⌋₊ : ℝ)) (hy : y ≤ τ (k + 1)) :
    excess M (Real.exp y) ≤ 3 / 2 := by
  have hch := rho_chain (fun b => ⌊Real.exp (τ b)⌋₊) R c h0 (fun b => (hp b).le) (k + 1)
    fun b hb => hR b (by omega)
  have hP : 0 < ∏ b ∈ range (k + 1), R (b + 1) := Finset.prod_pos fun b _ => hp _
  have hTN : ⌊Real.exp (τ k)⌋₊ ≤ ⌊Real.exp (τ (k + 1))⌋₊ := by exact_mod_cast hM1.trans hM2
  have hsub := (diag_sub (τ k) (τ (k + 1)) (τ k) y M hM1 hτ hy fun m h _ => h).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (Real.exp_le_exp.2 hy))⟩, hp.2⟩)
      fun p _ _ => by positivity).trans (block_le_ratio _ _ hTN _ (hR k le_rfl)))
  have hRN : R (k + 1) - 1 ≤ 3.465 * primeProduct ⌊Real.exp (τ (k + 1))⌋₊ :=
    le_of_mul_le_mul_right (by nlinarith) hP
  have hρ := primeProduct_anti _ _ (Nat.floor_le_of_le hM2)
  have hl4 : (1.386 : ℝ) ≤ Real.log 4 := by
    have := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  refine dg_of_H M _ ?_
  have := primeProduct_pos ⌊M⌋₊
  nlinarith

end
end L3GeoDiagNew

end DiagonalCells
end

section -- OneGridLevels
-- The levels of the one geometric grid and computed bounds of the exponential that prove them.

/-! The levels `floor (exp (gridTime a))` of the one geometric grid for the tail above `2^96`, computed with whole numbers,
and computed bounds of `exp (p/q)` from both sides that prove them. -/

open Real Finset
namespace OneGrid

-- The times of the one geometric grid, with ratio 51/50 and time 20 at row 95.
/-- The times of the one geometric grid for the tail: ratio `51/50`, and `t = 20` at `a = 95`. -/
noncomputable def gridTime (a : ℕ) : ℝ := 20 * (51 / 50) ^ a / (51 / 50) ^ 95

/-- Term `n` of the Taylor series of `exp (p/q)` times `10^30`, every step rounded down. -/
def expTerm (p q : ℕ) : ℕ → ℕ
  | 0 => 10^30
  | n+1 => expTerm p q n * p / (q * (n+1))

-- A computed lower bound for 10^30 times the exponential of p/q.
/-- A lower bound for `10^30 * exp (p/q)`: the series at `p/q/128`, squared seven times. -/
def expLow (p q : ℕ) : ℕ := (fun x => x^2 / 10^30)^[7] (∑ n ∈ range 27, expTerm p (q * 128) n)

/-- An upper bound for `10^30 * exp (p/q)`, for `p ≤ 64 q`. -/
def expHigh (p q : ℕ) : ℕ := (fun x => x^2 / 10^30 + 1)^[7] (∑ n ∈ range 27, expTerm p (q * 128) n + 100)

-- The level of a row, computed with whole numbers.
/-- The level of the grid: the whole part of `exp (gridTime a)`, computed. -/
def gridLevel (a : ℕ) : ℕ := expLow (20 * 50^(95-a)) (51^(95-a)) / 10^30

private lemma term_bounds (p q : ℕ) {x : ℝ} (hx : x = p / q) (n : ℕ) :
    (expTerm p q n : ℝ) ≤ 10^30 * (x^n / n.factorial) ∧
      (x ≤ 1/2 → 10^30 * (x^n / n.factorial) ≤ expTerm p q n + 2) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  induction n with
  | zero => norm_num [expTerm]
  | succ n ih =>
    have e : ((expTerm p q n * p : ℕ) : ℝ) / (q * (n+1) : ℕ) = expTerm p q n * (x / (n+1)) := by
      rw [hx, Nat.cast_mul, Nat.cast_mul, Nat.cast_add_one, mul_div_mul_comm]; ring
    have f : x^(n+1) / (n+1).factorial = x^n / n.factorial * (x / (n+1)) := by
      rw [Nat.factorial_succ, pow_succ]; push_cast; rw [div_mul_div_comm, mul_comm ((n:ℝ)+1)]
    rw [expTerm, f, ← mul_assoc]
    constructor
    · exact (Nat.cast_div_le).trans (e.le.trans (mul_le_mul_of_nonneg_right ih.1 (by positivity)))
    · intro h
      have d := Nat.lt_floor_add_one (((expTerm p q n * p : ℕ) : ℝ) / (q * (n+1) : ℕ))
      rw [Nat.floor_div_eq_div, e] at d
      have g : x / (n+1) ≤ 1/2 := (div_le_self hx0 (by simp)).trans h
      have := mul_le_mul_of_nonneg_right (ih.2 h) (show 0 ≤ x / (n+1) by positivity)
      linarith

private lemma exp_pow (p q : ℕ) : exp (p / (q * 128 : ℕ)) ^ 2^7 = exp (p / q) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

-- The computed value is a lower bound of the exponential.
/-- `expLow` is a lower bound of `10^30 * exp (p/q)`. -/
theorem exp_low_le (p q : ℕ) : (expLow p q : ℝ) ≤ 10^30 * exp (p / q) := by
  have key : ∀ (k x : ℕ) (y : ℝ), (x : ℝ) ≤ 10^30 * y →
      (((fun x => x^2 / 10^30)^[k] x : ℕ) : ℝ) ≤ 10^30 * y^2^k := by
    intro k x y h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply', show y^2^(k+1) = (y^2^k)^2 by rw [pow_succ, pow_mul]]
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ (by positivity), Nat.cast_pow]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ih 2).trans_eq ?_
      push_cast; ring
  rw [← exp_pow]
  refine key _ _ _ ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun n _ => (term_bounds p (q * 128) rfl n).1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) _) (by positivity)

/-- `expHigh` is an upper bound of `10^30 * exp (p/q)`, for `p ≤ 64 q`. -/
theorem le_exp_high (p q : ℕ) (hq : 0 < q) (h : p ≤ 64 * q) : 10^30 * exp (p / q) ≤ expHigh p q := by
  have key : ∀ (k x : ℕ) (y : ℝ), 0 ≤ y → 10^30 * y ≤ x →
      10^30 * y^2^k ≤ (((fun x => x^2 / 10^30 + 1)^[k] x : ℕ) : ℝ) := by
    intro k x y hy h
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply', show y^2^(k+1) = (y^2^k)^2 by rw [pow_succ, pow_mul]]
      set z := (fun x => x^2 / 10^30 + 1)^[k] x
      have d := Nat.lt_floor_add_one (((z^2 : ℕ) : ℝ) / (10^30 : ℕ))
      rw [Nat.floor_div_eq_div, div_lt_iff₀ (by positivity)] at d
      have := pow_le_pow_left₀ (show 0 ≤ 10^30 * y^2^k by positivity) ih 2
      push_cast at d ⊢; linarith
  rw [← exp_pow, expHigh]
  set x : ℝ := p / (q * 128 : ℕ) with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : x ≤ 1/2 := by
    have : (p : ℝ) ≤ 64 * q := by exact_mod_cast h
    rw [hx, div_le_iff₀ (by positivity)]; push_cast; linarith
  refine key _ _ _ (exp_pos _).le ?_
  have hs := sum_le_sum (s := range 27) fun n _ => (term_bounds p (q * 128) hx n).2 h2
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have hb := exp_bound' hx0 (h2.trans (by norm_num)) (show 0 < 27 by norm_num)
  have ht : x^27 * (27+1) / (Nat.factorial 27 * 27) ≤ (1/2)^27 * (27+1) / (Nat.factorial 27 * 27) := by
    gcongr
  have hn : (10^30 : ℝ) * ((1/2)^27 * (27+1) / (Nat.factorial 27 * 27)) ≤ 1 := by
    norm_num [Nat.factorial]
  push_cast at hs hb ⊢
  linarith

private lemma time_eq (a : ℕ) (ha : a ≤ 95) :
    ((20 * 50^(95-a) : ℕ) : ℝ) / (51^(95-a) : ℕ) = gridTime a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  rw [gridTime, hk, Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [mul_comm (20 : ℝ) ((51/50)^a), mul_div_mul_left _ _ (by positivity), div_pow (51 : ℝ), div_div_eq_mul_div]

private def high_level : ∀ a < 69, expHigh (20 * 50^(95-a)) (51^(95-a)) / 10^30 = gridLevel a := by
  decide +kernel

-- Up to row 68 the computed level is the true level.
/-- Up to `a = 68` the computed level is the whole part of `exp (gridTime a)`. -/
theorem grid_level_eq (a : ℕ) (ha : a ≤ 68) : ⌊exp (gridTime a)⌋₊ = gridLevel a := by
  have lo := exp_low_le (20 * 50^(95-a)) (51^(95-a))
  have hi := le_exp_high (20 * 50^(95-a)) (51^(95-a)) (by positivity)
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _))
  rw [time_eq a (by omega)] at lo hi
  have h := high_level a (by omega)
  rw [Nat.floor_eq_iff (exp_pos _).le]
  constructor
  · have : ((gridLevel a * 10^30 : ℕ) : ℝ) ≤ expLow (20 * 50^(95-a)) (51^(95-a)) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at this; linarith
  · have : expHigh (20 * 50^(95-a)) (51^(95-a)) < (gridLevel a + 1) * 10^30 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
    have : (expHigh (20 * 50^(95-a)) (51^(95-a)) : ℝ) < (gridLevel a + 1) * 10^30 := by
      exact_mod_cast this
    linarith

private def half_pos : ∀ a < 96, 0 < expLow (20 * 50^(95-a)) (2 * 51^(95-a)) := by
  decide +kernel

-- A computed positive lower bound for the square root of the exponential of a grid time.
/-- A computed positive lower bound for the square root of `exp (gridTime a)`. -/
theorem grid_sqrt_low (a : ℕ) (ha : a ≤ 95) :
    0 < expLow (20 * 50^(95-a)) (2 * 51^(95-a)) ∧
      (expLow (20 * 50^(95-a)) (2 * 51^(95-a)) : ℝ) ≤ 10^30 * √(exp (gridTime a)) := by
  refine ⟨half_pos a (by omega), ?_⟩
  rw [← exp_half, ← time_eq a ha, div_div, mul_comm _ (2:ℝ)]
  exact_mod_cast exp_low_le (20 * 50^(95-a)) (2 * 51^(95-a))

end OneGrid
end

section -- GridCellSteps
-- The steps on the one geometric grid: the bounds of a cell and of the tail of a row follow from the row before.

/-!
Steps on the one geometric grid `t_a = OneGrid.gridTime a` (ratio `q = 51/50 = gridQ`, row `a`, levels `N_a = rowLevel a`):
the cell bounds of a row, the step of one cell from the row before, the step of the tail bound from row `a - 1` to row
`a`, and the last cell. The table of the cells is an argument (`L`, `U`), the ratio of the `ρ`-values too.
-/

namespace OneGrid
noncomputable section

-- The time of a row is 51/50 times the time of the row before.
/-- The time of row `a` is `q` times the time of row `a - 1`. -/
lemma gridTime_pred (a : ℕ) (ha : 1 ≤ a) : gridTime a = gridQ * gridTime (a - 1) := by
  unfold gridTime gridQ
  nth_rw 1 [← Nat.sub_add_cancel ha]
  rw [pow_succ]; ring

-- Every time of the grid is positive.
lemma gridTime_pos (a : ℕ) : 0 < gridTime a := by unfold gridTime; positivity

-- The times of the grid grow with the row.
lemma gridTime_mono {a b : ℕ} (h : a ≤ b) : gridTime a ≤ gridTime b := by
  unfold gridTime; gcongr; norm_num

-- Every time of the grid is at least 3.04.
lemma gridTime_ge_three (a : ℕ) : 3.04 ≤ gridTime a := by
  refine le_trans ?_ (gridTime_mono (Nat.zero_le a))
  unfold gridTime; norm_num

-- From row 95 on the time of the grid is at least 20.
lemma gridTime_ge_twenty (a : ℕ) (ha : 95 ≤ a) : 20 ≤ gridTime a := by
  refine le_trans (le_of_eq ?_) (gridTime_mono ha)
  unfold gridTime; exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))).symm

-- The level of a row: the whole part of the exponential of its time.
/-- The level of row `a` of the grid: `⌊exp t_a⌋`. -/
abbrev rowLevel (a : ℕ) : ℕ := ⌊Real.exp (gridTime a)⌋₊

lemma rowLevel_prev (a : ℕ) : (rowLevel (a - 1) : ℝ) ≤ rowLevel a :=
  Nat.cast_le.2 (Nat.floor_mono (Real.exp_le_exp.2 (gridTime_mono (Nat.sub_le a 1))))

-- Says that a property holds at every level and height of one cell of one row.
/-- `P M y` holds on cell `n` of row `a`: for every level `M` of the row and every height `y` with
`t_a q^(n-1) < y ≤ t_a q^n`. Cell `0` is the diagonal `(t_(a-1), t_a]`. -/
def OnCell (a n : ℕ) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ M y : ℝ, (rowLevel (a - 1) : ℝ) ≤ M → M ≤ rowLevel a → gridTime a * gridQ ^ n / gridQ < y →
    y ≤ gridTime a * gridQ ^ n → P M y

-- Says that the excess lies between the two given bounds on one cell of one row.
/-- Cell `n` of row `a` has the bounds `L a n` and `U a n`. -/
def CellBounds (L U : ℕ → ℕ → ℝ) (a n : ℕ) : Prop :=
  OnCell a n fun M y => L a n ≤ excess M (Real.exp y) ∧ excess M (Real.exp y) ≤ U a n

-- The lower end of a cell is the upper end of the cell before it.
/-- `t q^(k+1) / q = t q^k`: the lower end of cell `k+1` is the upper end of cell `k`. -/
lemma mul_pow_succ_div (τ : ℝ) (k : ℕ) : τ * gridQ ^ (k + 1) / gridQ = τ * gridQ ^ k := by
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ gridQ_pos.ne']

/-- Finding the cell of a height `z` between the cells `mlo` and `mhi`. -/
lemma find_cell (z τ : ℝ) (hτ : 0 < τ) (mlo mhi : ℕ) (c d : ℝ) (hc : c = gridQ ^ mhi)
    (hd : d = gridQ ^ mlo) (h1 : τ * d / gridQ < z) (h2 : z ≤ τ * c) :
    ∃ m : ℕ, mlo ≤ m ∧ m ≤ mhi ∧ τ * gridQ ^ m / gridQ < z ∧ z ≤ τ * gridQ ^ m := by
  subst hc hd
  have hm : mlo ≤ mhi := by
    rw [← Nat.lt_succ_iff, ← pow_lt_pow_iff_right₀ gridQ_gt_one]
    have := lt_of_mul_lt_mul_left (((div_lt_iff₀ gridQ_pos).1 h1).trans_le
      ((mul_le_mul_of_nonneg_right h2 gridQ_pos.le).trans_eq (mul_assoc _ _ _))) hτ.le
    rwa [pow_succ]
  induction mhi, hm using Nat.le_induction with
  | base => exact ⟨mlo, le_rfl, le_rfl, h1, h2⟩
  | succ k hk ih =>
    rcases le_or_gt z (τ * gridQ ^ k) with h | h
    · obtain ⟨m, a1, a2, a3⟩ := ih h
      exact ⟨m, a1, a2.trans k.le_succ, a3⟩
    · exact ⟨k + 1, hk.trans k.le_succ, le_rfl, by rwa [mul_pow_succ_div], h2⟩

/-- A prime `p` of the block `(N_(a-1), M]`, `M ≤ N_a`: `p - 1/2` is a level of row `a`, `t_(a-1) < log p ≤ t_a`,
and `e^y / p = e^(y - log p)`. -/
lemma prime_in_block (a : ℕ) (M : ℝ) (hM : M ≤ rowLevel a) (p : ℕ)
    (hp : p ∈ (Finset.Ioc (rowLevel (a - 1)) ⌊M⌋₊).filter Nat.Prime) :
    2 ≤ p ∧ (rowLevel (a - 1) : ℝ) ≤ (p : ℝ) - 1 / 2 ∧ (p : ℝ) - 1 / 2 ≤ rowLevel a ∧
      gridTime (a - 1) < Real.log p ∧ Real.log p ≤ gridTime a ∧ ∀ y, Real.exp y / p = Real.exp (y - Real.log p) := by
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpp⟩ := hp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hpp.pos
  have hlo : (rowLevel (a - 1) : ℝ) + 1 ≤ p := by exact_mod_cast h1
  have hhi : (p : ℝ) ≤ rowLevel a := Nat.cast_le.2 (h2.trans (Nat.floor_le_of_le hM))
  refine ⟨hpp.two_le, by linarith, by linarith, ?_, ?_, fun y => by rw [Real.exp_sub, Real.exp_log hp0]⟩
  · rw [Real.lt_log_iff_exp_lt hp0]; exact (Nat.lt_floor_add_one _).trans_le hlo
  · rw [Real.log_le_iff_le_exp hp0]; exact hhi.trans (Nat.floor_le (Real.exp_pos _).le)

lemma four_mul_le (a : ℕ) (M y : ℝ) (hM : M ≤ rowLevel a) (hy : gridTime a + 1.3863 ≤ y) : 4 * M ≤ Real.exp y := by
  have h := Real.exp_le_exp.2 (show gridTime a + Real.log 4 ≤ y by linarith [log_four_below])
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h
  linarith [hM.trans (Nat.floor_le (Real.exp_pos (gridTime a)).le)]

/-- One step in the level, from `N_(a-1)` to a level `M` of row `a`: an upper and a lower bound of `D` at `M`, from
`D` at the primes of the block and at `N_(a-1)`. -/
lemma level_step (a : ℕ) (R : ℝ) (hR : primeProduct (rowLevel (a - 1)) ≤ R * primeProduct (rowLevel a))
    (M x W W' L U : ℝ) (hM1 : (rowLevel (a - 1) : ℝ) ≤ M) (hM2 : M ≤ rowLevel a) (hx : 0 ≤ x)
    (hP : ∀ p ∈ (Finset.Ioc (rowLevel (a - 1)) ⌊M⌋₊).filter Nat.Prime,
      -W ≤ excess ((p : ℝ) - 1 / 2) (x / p) ∧ excess ((p : ℝ) - 1 / 2) (x / p) ≤ W')
    (hD : L ≤ excess (rowLevel (a - 1)) x ∧ excess (rowLevel (a - 1)) x ≤ U) :
    (∀ Ub, 0 ≤ W → 0 ≤ Ub → R * (U + W) - W ≤ Ub → excess M x ≤ Ub) ∧
      (∀ Lb, 0 ≤ W' → Lb ≤ 0 → Lb ≤ R * (L - W') + W' → 4 * M ≤ x → Lb ≤ excess M x) := by
  have hcore := excess_recursion _ M x W W' _ _ hM1 hx hP hD.1 hD.2
  have hR0 : 0 ≤ R := (pos_of_mul_pos_left ((primeProduct_pos _).trans_le hR) (primeProduct_pos _).le).le
  have hRM := hR.trans (mul_le_mul_of_nonneg_left (primeProduct_anti _ _ (Nat.floor_le_of_le hM2)) hR0)
  exact ⟨fun _ hW hU0 hU => upper_step_arith (primeProduct_pos _) (primeProduct_pos _).le hRM hW hcore.1 hU0 hU,
    fun _ hW' hL0 hL h4 => lower_step_arith (primeProduct_pos _) (primeProduct_pos _).le hRM hW' (hcore.2 h4) hL0 hL⟩

set_option maxRecDepth 999 in
-- A cell high enough has a height window wider than log 4.
/-- The window of a cell: `t (q^(n-1) - 1) ≥ 1.3863 > log 4` holds for `t ≥ 3.04`, `n ≥ 40` and for `t ≥ 20`, `n ≥ 5`. -/
lemma cell_window (a n : ℕ) (h : 3.04 ≤ gridTime a ∧ 40 ≤ n ∨ 20 ≤ gridTime a ∧ 5 ≤ n) :
    1.3863 ≤ gridTime a * (gridQ ^ (n - 1) - 1) := by
  have h1 : (1.0824 : ℝ) ≤ gridQ ^ 4 := by unfold gridQ; norm_num
  have h2 : (1.485 : ℝ) ≤ gridQ ^ 20 := by unfold gridQ; norm_num
  rcases h with ⟨ht, hn⟩ | ⟨ht, hn⟩
  · nlinarith [pow_le_pow_right₀ gridQ_gt_one.le (show 20 ≤ n - 1 by omega)]
  · nlinarith [pow_le_pow_right₀ gridQ_gt_one.le (show 4 ≤ n - 1 by omega)]

set_option maxRecDepth 999 in
-- The bounds of one cell follow from cells of the same row and one cell of the row before.
/-- The step of one cell: cell `n ≥ 1` of row `a ≥ 1` from the cells `mlo .. mhi` of row `a` and cell `n+1` of row
`a-1`. The upper bound comes first; the lower bound needs the window of `cell_window`. -/
theorem cell_step (L U : ℕ → ℕ → ℝ) (a n mlo mhi : ℕ) (hi : 1 ≤ a) (hn : 1 ≤ n) (R W W' : ℝ)
    (hR : primeProduct (rowLevel (a - 1)) ≤ R * primeProduct (rowLevel a))
    (hcells : ∀ m, mlo ≤ m → m ≤ mhi → CellBounds L U a m)
    (hW : ∀ m, mlo ≤ m → m ≤ mhi → -W ≤ L a m ∧ U a m ≤ W')
    (hlo : mlo = 0 ∨ gridQ ^ (mlo - 1) ≤ gridQ ^ (n - 1) - 1)
    (hhi : gridQ ^ n - 1 / gridQ ≤ gridQ ^ mhi)
    (hex : gridQ ^ (n - 1) - 1 < 1 / gridQ → 1 ≤ W ∧ 0 ≤ W')
    (hprev : CellBounds L U (a - 1) (n + 1)) :
    OnCell a n fun M y =>
      (0 ≤ W → 0 ≤ U a n → R * (U (a - 1) (n + 1) + W) - W ≤ U a n → excess M (Real.exp y) ≤ U a n) ∧
      (1.3863 ≤ gridTime a * (gridQ ^ (n - 1) - 1) → 0 ≤ W' → L a n ≤ 0 →
        L a n ≤ R * (L (a - 1) (n + 1) - W') + W' → L a n ≤ excess M (Real.exp y)) := by
  intro M y hM1 hM2 hy1 hy2
  have hτ0 := gridTime_pos a
  have hτ : gridTime a / gridQ = gridTime (a - 1) := by
    rw [gridTime_pred a hi, mul_div_cancel_left₀ _ gridQ_pos.ne']
  have e : gridTime (a - 1) * gridQ ^ (n + 1) = gridTime a * gridQ ^ n := by rw [gridTime_pred a hi, pow_succ]; ring
  have hyn : gridTime a * gridQ ^ (n - 1) < y := by
    rwa [← mul_pow_succ_div, Nat.sub_add_cancel hn]
  have hstep := level_step a R hR M (Real.exp y) W W' _ _ hM1 hM2 (Real.exp_pos _).le (fun p hp => by
    obtain ⟨hp2, hl1, hl2, h1, h2, hz⟩ := prime_in_block a M hM2 p hp
    rw [hz]
    have hz1 : gridTime a * (gridQ ^ (n - 1) - 1) < y - Real.log p := by rw [mul_sub_one]; linarith
    rcases lt_or_ge (gridTime a / gridQ) (y - Real.log p) with hs | hs
    · obtain ⟨m, m1, m2, c1, c2⟩ := find_cell (y - Real.log p) (gridTime a) hτ0 mlo mhi _ _ rfl rfl (by
        rcases mlo with _ | j
        · rwa [pow_zero, mul_one]
        · rw [mul_pow_succ_div]
          exact (mul_le_mul_of_nonneg_left (hlo.resolve_left j.succ_ne_zero) hτ0.le).trans_lt hz1) (by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hhi hτ0.le)
        rw [mul_sub, mul_one_div]; linarith)
      obtain ⟨h3, h4⟩ := hcells m m1 m2 _ _ hl1 hl2 c1 c2
      obtain ⟨h5, h6⟩ := hW m m1 m2
      exact ⟨h5.trans h3, h4.trans h6⟩
    · obtain ⟨hW1, hW2⟩ := hex (lt_of_mul_lt_mul_left (by rw [mul_one_div]; exact hz1.trans_le hs) hτ0.le)
      have hlt : Real.exp (y - Real.log p) < (p : ℝ) := (Real.exp_le_exp.2 (hs.trans_eq hτ)).trans_lt
        ((Real.lt_log_iff_exp_lt (Nat.cast_pos.2 (by omega))).1 h1)
      have hD : excess ((p : ℝ) - 1 / 2) (Real.exp (y - Real.log p)) = -1 := by
        unfold excess; rw [roughSum_zero_half p hp2 _ hlt]; simp
      rw [hD]
      exact ⟨by linarith, by linarith⟩)
    (hprev _ y (rowLevel_prev _) le_rfl (by rw [e]; exact hy1) (by rw [e]; exact hy2))
  exact ⟨fun hW0 hU0 hU => hstep.1 _ hW0 hU0 hU, fun hwin hW'0 hL0 hL =>
    hstep.2 _ hW'0 hL0 hL (four_mul_le a M y hM2 (by rw [mul_sub_one] at hwin; linarith))⟩

lemma c_ge (c d : ℝ) (hc : c = gridQ ^ 172) (hd : d = gridQ ^ 171) : 30 ≤ c ∧ d / gridQ ≤ c - 1 := by
  have h : c = gridQ ^ 170 * (gridQ * gridQ) := by rw [hc]; ring
  have hg : gridQ * gridQ = 2601 / 2500 := by unfold gridQ; norm_num
  have e : d / gridQ = gridQ ^ 170 := by rw [hd, pow_succ, mul_div_cancel_right₀ _ gridQ_pos.ne']
  have : (289 / 10 : ℝ) ≤ gridQ ^ 170 := by unfold gridQ; norm_num
  rw [h, hg, e]; constructor <;> nlinarith

-- The exponential tail bound of a row from a chosen starting height on.
/-- The tail bound of row `a` from height `t_a c`, with `c` any number (`c = q^172` is used). -/
def RowTailFrom (c : ℝ) (a : ℕ) : Prop :=
  ∀ M y : ℝ, (rowLevel (a - 1) : ℝ) ≤ M → M ≤ rowLevel a → gridTime a * c < y →
    |excess M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gridTime a - c))

-- The tail bound of a row above its last ordinary cell.
/-- The tail bound of row `a`: above the cell 172, `|D| ≤ 10^-6 exp (-(y / t_a - q^172))`. -/
def RowTail (a : ℕ) : Prop := RowTailFrom (gridQ ^ 172) a

set_option maxRecDepth 999 in
-- The tail bound of a row follows from the row before and two of its own cells.
/-- The tail bound of row `a` from row `a - 1`, the cells 171, 172 of row `a`, and the ratio `R`. -/
theorem row_tail_step (L U : ℕ → ℕ → ℝ) (a : ℕ) (ha : 1 ≤ a) (R : ℝ) (hR2 : R ≤ 1.0455)
    (hrat : primeProduct (rowLevel (a - 1)) ≤ R * primeProduct (rowLevel a)) (hprev : RowTail (a - 1))
    (hcells : ∀ m, (m = 171 ∨ m = 172) → CellBounds L U a m)
    (hU : ∀ m, (m = 171 ∨ m = 172) → U a m ≤ 3 / 10 ^ 6)
    (hL : ∀ m, (m = 171 ∨ m = 172) → -(3 / 10 ^ 6) ≤ L a m) : RowTail a := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gridQ ^ 172 := ⟨_, rfl⟩
  have hp : RowTailFrom c (a - 1) := by rw [hc]; exact hprev
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = gridQ ^ 171 := ⟨_, rfl⟩
  have hf := c_ge c d hc hd
  have hτ0 := gridTime_pos a
  have hτp := gridTime_pred a ha
  have hτp0 := gridTime_pos (a - 1)
  have he0 := Real.exp_pos 1
  have hfc := fun z => find_cell z _ hτ0 171 172 c d hc hd
  have hR : RowTailFrom c a → RowTail a := by rw [hc]; exact id
  clear hc hd
  suffices key : ∀ k : ℕ, ∀ M y : ℝ, (rowLevel (a - 1) : ℝ) ≤ M → M ≤ rowLevel a →
      gridTime a * c < y → y ≤ gridTime a * c + k * gridTime (a - 1) →
      |excess M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gridTime a - c)) by
    refine hR fun M y hM1 hM2 hy => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ((y - gridTime a * c) / gridTime (a - 1))
    rw [div_le_iff₀ hτp0] at hk
    exact key k M y hM1 hM2 hy (by linarith)
  intro k
  induction k with
  | zero =>
    intro M y _ _ h1 h2
    simp at h2; linarith
  | succ k ih =>
    intro M y hM1 hM2 hy1 hy2
    push_cast at hy2
    have hr : c < y / gridTime a := by rw [lt_div_iff₀ hτ0]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (-(y / gridTime a - c)) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact Real.exp_pos _
    obtain ⟨W, hW⟩ : ∃ W, W = 3 / 10 ^ 6 * Real.exp 1 * s := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have hUp : Real.exp (-(y / gridTime (a - 1) - c)) ≤ 0.5619 * s := by
      have : -(y / gridTime (a - 1) - c) = -(y / gridTime a - c) + -(y / gridTime a / 50) := by
        rw [hτp]; unfold gridQ; field_simp; ring
      rw [this, Real.exp_add, ← hs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      have h6 : 3 / 5 ≤ y / gridTime a / 50 := by linarith
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / gridTime a / 50 by linarith)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num only; nlinarith only [h6, this]
    have hD := (hp (rowLevel (a - 1)) y (rowLevel_prev _) le_rfl (by
        have : gridTime (a - 1) ≤ gridTime a := gridTime_mono (Nat.sub_le a 1)
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ c by linarith)
        linarith)).trans (mul_le_mul_of_nonneg_left hUp (by norm_num))
    have hstep := level_step a R hrat M (Real.exp y) W W _ _ hM1 hM2 (Real.exp_pos _).le (fun p hpm => by
      obtain ⟨-, hl1, hl2, h1, h2, hz⟩ := prime_in_block a M hM2 p hpm
      rw [hz]
      have hz1 : gridTime a * (c - 1) < y - Real.log p := by rw [mul_sub_one]; linarith
      have hr1 : y / gridTime a - 1 ≤ (y - Real.log p) / gridTime a := by
        rw [le_div_iff₀ hτ0, sub_mul, div_mul_cancel₀ _ hτ0.ne']; linarith
      have hW3 : ∀ x, y / gridTime a - c - 1 ≤ x → 3 / 10 ^ 6 * Real.exp (-x) ≤ W := fun x hx => by
        rw [hW, hs, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      refine abs_le.1 ?_
      rcases lt_or_ge (gridTime a * c) (y - Real.log p) with hcase | hcase
      · refine (ih _ _ hl1 hl2 hcase (by linarith)).trans
          (le_trans ?_ (hW3 ((y - Real.log p) / gridTime a - c) (by linarith)))
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
      · obtain ⟨m, m1, m2, c1, c2⟩ := hfc (y - Real.log p) (by
          rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hf.2 hτ0.le).trans_lt hz1) hcase
        have hm : m = 171 ∨ m = 172 := by omega
        obtain ⟨h3, h4⟩ := hcells m hm _ _ hl1 hl2 c1 c2
        have hrle : y / gridTime a - c - 1 ≤ 0 := by
          have : y / gridTime a ≤ c + 1 := by rw [div_le_iff₀ hτ0]; linarith
          linarith
        have := hW3 0 hrle
        rw [neg_zero, Real.exp_zero, mul_one] at this
        have := hU m hm
        have := hL m hm
        exact abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.1 hD)
    have hUb : R * (1 / 10 ^ 6 * (0.5619 * s) + W) - W ≤ 1 / 10 ^ 6 * s := by
      have := mul_le_mul_of_nonneg_right hR2 (show 0 ≤ 1 / 10 ^ 6 * (0.5619 * s) + W by positivity)
      have := mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hs0.le
      rw [hW] at *; linarith
    have h4 : 4 * M ≤ Real.exp y := by
      have := mul_le_mul_of_nonneg_left hf.1 hτ0.le
      exact four_mul_le a M y hM2 (by linarith [gridTime_ge_three a])
    have hUb0 : 0 ≤ 1 / 10 ^ 6 * s := by positivity
    rw [abs_le, ← hs]
    exact ⟨hstep.2 _ hW0 (by linarith) (by linarith) h4, hstep.1 _ hW0 hUb0 hUb⟩

set_option maxRecDepth 999 in
-- The tail bound of a row also bounds its last cell.
/-- The last cell 173 of row `a` as a cell bound, when `L a 173 ≤ -10^-6` and `10^-6 ≤ U a 173`. -/
theorem tail_cell_bounds (L U : ℕ → ℕ → ℝ) (a : ℕ) (h : RowTail a) (hL : L a 173 ≤ -(1 / 10 ^ 6))
    (hU : 1 / 10 ^ 6 ≤ U a 173) : CellBounds L U a 173 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gridQ ^ 172 := ⟨_, rfl⟩
  have hp : RowTailFrom c a := by rw [hc]; exact h
  suffices roughSum : ∀ n, n = 172 + 1 → L a n ≤ -(1 / 10 ^ 6) → 1 / 10 ^ 6 ≤ U a n → CellBounds L U a n from
    roughSum _ rfl hL hU
  intro n hn hL hU M y hM1 hM2 hy1 _
  rw [hn, mul_pow_succ_div, ← hc] at hy1
  have hr : c < y / gridTime a := by rw [lt_div_iff₀ (gridTime_pos a), mul_comm]; exact hy1
  have hb := abs_le.1 ((hp M y hM1 hM2 hy1).trans
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 (by linarith))))
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end
end OneGrid
end

section -- OneGridFirstRow
-- The bounds of the first row of the one grid, where the levels are at most 21.

/-!
The first row (a = 0) of the one geometric grid: `t_0 = OneGrid.gridTime 0 = 20/(51/50)^95 = 3.0479`, the levels `M ≤ 21`
(primes 2 to 19, `ρ_20 = 1658880/9699690`). Here `D = excess M (exp y)`. Three facts are proved, with the form of the
cell invariant and of the tail bound that the rows of the grid use:
cells `n = 1 .. 172` (`first_row_table`: `y > t_0 q^(n-1)`, `e` a lower bound of `10^30 exp y`),
the tail `y > t_0 q^172` (`first_row_tail`), and the diagonal cell `y ∈ (t_0/q, t_0]` (`first_row_diag`).
-/

namespace FirstRow
open Finset

/-- The Legendre bound in units `10^-10`: `1024 / (x log 4 ρ_20)` for `x ≥ e / 10^30`. -/
def legendreBound (e : ℕ) : ℕ := 1024 * 10 ^ 30 * 10 ^ 10 * 9699690 * 10 ^ 10 / (e * 13862943606 * 1658880) + 1

/-- The plain bound in units `10^-10`: from `H ≤ log 4 + 4/x`, as `(1 + 4/(x log 4)) / ρ_20 - 1`. -/
def plainBound (e : ℕ) : ℕ :=
  (10 ^ 10 + 4 * 10 ^ 30 * 10 ^ 20 / (e * 13862943606) + 1) * 9699690 / 1658880 + 1 - 10 ^ 10

lemma nat_div_succ (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : (a : ℝ) ≤ ((b * (a / b + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ a hb).le
  push_cast at h ⊢; linarith

lemma log_four_low : (13862943606 : ℝ) / 10 ^ 10 ≤ Real.log 4 := by
  have h := Real.log_two_gt_d9
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
  norm_num at h ⊢; linarith

-- A lower bound of the prime product for every level up to 21.
lemma rho_floor (M : ℝ) (hM : M ≤ 21) : (1658880 : ℝ) / 9699690 ≤ primeProduct ⌊M⌋₊ := by
  have h : primeProduct 21 = 1658880 / 9699690 := by
    unfold primeProduct
    rw [show (Finset.range 22).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19} by decide]
    norm_num [Finset.prod_insert]
  exact h ▸ primeProduct_anti _ _ (Nat.floor_le_of_le (by exact_mod_cast hM))

-- The exponential of 3 lies between 20 and 20.09.
lemma exp_three : 20 < Real.exp 3 ∧ Real.exp 3 < 20.09 := by
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [h]
  exact ⟨by nlinarith [pow_le_pow_left₀ (by norm_num) h1.le 3],
    by nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 3]⟩

-- Bounds for the time of row zero of the grid.
lemma first_time : 3 ≤ OneGrid.gridTime 0 ∧ OneGrid.gridTime 0 < 3.05 ∧ 2.98 ≤ OneGrid.gridTime 0 / (51 / 50) := by
  unfold OneGrid.gridTime; norm_num

-- The excess is never below -1.
lemma excess_ge_neg_one (M x : ℝ) : -1 ≤ excess M x := by
  have h : 0 ≤ roughSum M x := by unfold roughSum; exact Finset.sum_nonneg (fun m _ => by positivity)
  have := div_nonneg h (mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4)) (primeProduct_pos ⌊M⌋₊)).le
  unfold excess; linarith

lemma plain_H (T x : ℝ) (hT : 0 ≤ T) (hx : 4 ≤ x) : roughSum T x ≤ Real.log 4 + 4 / x := by
  rw [roughSum_eq_sieved T x hT hx]
  have h1 : sievedSum ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) ⌊x⌋₊ ≤ sievedSum ∅ ⌊x⌋₊ := by
    unfold sievedSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, by simp⟩
    · intros; positivity
  have h2 := sievedSum_error ∅ (by simp) ⌊x⌋₊
  rw [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one, one_mul] at h2
  have h3 : 4 / ((⌊x⌋₊ : ℝ) + 1) ≤ 4 / x :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.lt_floor_add_one x).le
  linarith [(abs_le.1 h2).2]

/-- Legendre with `2^8` divisors: `|D| ≤ 1024 e^(-y) / (b_0 r_0)`, for `0 ≤ M ≤ 21`, `y ≥ 3`. -/
def legendre_core (M y : ℝ) (hM0 : 0 ≤ M) (hM : M ≤ 21) (hy : 3 ≤ y) :
    |excess M (Real.exp y)| ≤ 1024 * Real.exp (-y) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690)) := by
  have hx : 4 ≤ Real.exp y := by linarith [exp_three.1, Real.exp_le_exp.2 hy]
  have h := excess_small_level 21 M _ hM0 (by exact_mod_cast hM) hx
  rw [show Nat.primeCounting 21 = 8 by decide +kernel] at h
  have hr := rho_floor 21 le_rfl
  simp only [Nat.floor_ofNat] at hr
  refine h.trans ?_
  rw [Real.exp_neg, show (4 : ℝ) * 2 ^ 8 / (Real.exp y * Real.log 4 * primeProduct 21)
    = 1024 * (Real.exp y)⁻¹ / (Real.log 4 * primeProduct 21) by field_simp; norm_num]
  have := log_four_low
  gcongr

/-- From `H ≤ log 4 + 4/x`: `D ≤ (1 + 4 e^(-y)/b_0)/r_0 - 1`, for `0 ≤ M ≤ 21`, `y ≥ 3`. -/
lemma plain_core (M y : ℝ) (hM0 : 0 ≤ M) (hM : M ≤ 21) (hy : 3 ≤ y) :
    excess M (Real.exp y) ≤ (1 + 4 * Real.exp (-y) / (13862943606 / 10 ^ 10)) / (1658880 / 9699690) - 1 := by
  have hx : 4 ≤ Real.exp y := by linarith [exp_three.1, Real.exp_le_exp.2 hy]
  have hH := plain_H M _ hM0 hx
  have hL := log_four_low
  have hρ := rho_floor M hM
  have hρ0 := primeProduct_pos ⌊M⌋₊
  rw [show 4 / Real.exp y = 4 * Real.exp (-y) by rw [Real.exp_neg]; field_simp] at hH
  have : roughSum M (Real.exp y) / (Real.log 4 * primeProduct ⌊M⌋₊) ≤ (1 + 4 * Real.exp (-y) / (13862943606 / 10 ^ 10)) / (1658880 / 9699690) := by
    calc _ ≤ (Real.log 4 + 4 * Real.exp (-y)) / (Real.log 4 * primeProduct ⌊M⌋₊) := by gcongr
      _ = (1 + 4 * Real.exp (-y) / Real.log 4) / primeProduct ⌊M⌋₊ := by field_simp
      _ ≤ _ := by gcongr
  unfold excess; linarith

lemma sub_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-- The cells of the first row: for `e ≤ 10^30 exp y`, `y ≥ t_0`, `0 ≤ M ≤ 21`, `D` is below `legendreBound e / 10^10`
and `plainBound e / 10^10`, and `-D` is below `legendreBound e / 10^10` and below `1`. -/
theorem first_row_cell (e : ℕ) (M y : ℝ) (he0 : 0 < e) (he : (e : ℝ) ≤ 10 ^ 30 * Real.exp y)
    (hM0 : 0 ≤ M) (hM : M ≤ 21) (hy : OneGrid.gridTime 0 ≤ y) :
    |excess M (Real.exp y)| ≤ (legendreBound e : ℝ) / 10 ^ 10 ∧
    excess M (Real.exp y) ≤ (plainBound e : ℝ) / 10 ^ 10 ∧ -1 ≤ excess M (Real.exp y) := by
  have hy3 := first_time.1.trans hy
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hε : Real.exp (-y) ≤ 10 ^ 30 / e := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) he']; linarith
  refine ⟨?_, ?_, excess_ge_neg_one _ _⟩
  · refine (legendre_core M y hM0 hM hy3).trans ?_
    have h := nat_div_succ (1024 * 10 ^ 30 * 10 ^ 10 * 9699690 * 10 ^ 10) (e * 13862943606 * 1658880) (by positivity)
    have key : 1024 * (10 ^ 30 / (e : ℝ)) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690))
        = ((1024 * 10 ^ 30 * 10 ^ 10 * 9699690 * 10 ^ 10 : ℕ) : ℝ) / ((e * 13862943606 * 1658880 : ℕ) : ℝ) / 10 ^ 10 := by
      push_cast; field_simp; ring
    calc _ ≤ 1024 * (10 ^ 30 / (e : ℝ)) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690)) := by gcongr
      _ ≤ _ := by rw [key]; exact div_le_div_of_nonneg_right h (by positivity)
  · refine (plain_core M y hM0 hM hy3).trans ?_
    have h1 := nat_div_succ (4 * 10 ^ 30 * 10 ^ 20) (e * 13862943606) (by positivity)
    have h2 := nat_div_succ ((10 ^ 10 + 4 * 10 ^ 30 * 10 ^ 20 / (e * 13862943606) + 1) * 9699690) 1658880 (by norm_num)
    have h3 := sub_cast ((10 ^ 10 + 4 * 10 ^ 30 * 10 ^ 20 / (e * 13862943606) + 1) * 9699690 / 1658880 + 1) (10 ^ 10)
    have hw : 4 * Real.exp (-y) / (13862943606 / 10 ^ 10)
        ≤ (((4 * 10 ^ 30 * 10 ^ 20 : ℕ) : ℝ) / ((e * 13862943606 : ℕ) : ℝ)) / 10 ^ 10 := by
      calc _ ≤ 4 * (10 ^ 30 / (e : ℝ)) / (13862943606 / 10 ^ 10) := by gcongr
        _ = _ := by push_cast; field_simp; ring
    unfold plainBound
    have e1 : (1 + 4 * Real.exp (-y) / (13862943606 / 10 ^ 10)) / (1658880 / 9699690)
        = (1 + 4 * Real.exp (-y) / (13862943606 / 10 ^ 10)) * 9699690 / 1658880 := by field_simp
    rw [e1]
    push_cast at hw h1 h2 h3 ⊢
    linarith

-- The formula values of the first row bound the excess on its cells.
/-- The table value of cell `n ≤ 172` of the first row: `D` lies between `-lower` and `upper`, in units `10^-10`:
upper `max (min leg plain) 10000`, lower `max (min leg boundUnit) 10000` with `boundUnit = 10^10`. -/
theorem first_row_table (e : ℕ) (M y : ℝ) (he0 : 0 < e) (he : (e : ℝ) ≤ 10 ^ 30 * Real.exp y)
    (hM0 : 0 ≤ M) (hM : M ≤ 21) (hy : OneGrid.gridTime 0 ≤ y) :
    excess M (Real.exp y) ≤ ((max (min (legendreBound e) (plainBound e)) 10000 : ℕ) : ℝ) / 10 ^ 10 ∧
    -(((max (min (legendreBound e) (10 ^ 10)) 10000 : ℕ) : ℝ) / 10 ^ 10) ≤ excess M (Real.exp y) := by
  obtain ⟨h1, h2, h3⟩ := first_row_cell e M y he0 he hM0 hM hy
  have l1 := (abs_le.1 h1).1
  have m1 : ((min (legendreBound e) (plainBound e) : ℕ) : ℝ) ≤ ((max (min (legendreBound e) (plainBound e)) 10000 : ℕ) : ℝ) :=
    by exact_mod_cast le_max_left _ _
  have m2 : ((min (legendreBound e) (10 ^ 10) : ℕ) : ℝ) ≤ ((max (min (legendreBound e) (10 ^ 10)) 10000 : ℕ) : ℝ) :=
    by exact_mod_cast le_max_left _ _
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right m1 (by norm_num))
    rcases min_choice (legendreBound e) (plainBound e) with h | h <;> rw [h]
    · exact (le_abs_self _).trans h1
    · exact h2
  · refine le_trans (neg_le_neg (div_le_div_of_nonneg_right m2 (by norm_num))) ?_
    rcases min_choice (legendreBound e) (10 ^ 10) with h | h <;> rw [h]
    · exact l1
    · push_cast; linarith

/-- The number of cells of a row. -/
def cellCount : ℕ := 172

-- The tail bound of the first row.
/-- The tail of the first row, in the form of the tail bound of the grid rows, with `t = t_0` and `r = q^172 = 30.1`: for `y > t r`,
`|D| ≤ 10^-6 exp (-(y/t - r))`. It follows from Legendre alone. (`t`, `r` are variables: a strict `<` on the closed
real numbers breaks a linter.) -/
theorem first_row_tail (t r M y : ℝ) (ht : t = OneGrid.gridTime 0) (hr : r = (51 / 50) ^ cellCount) (hM0 : 0 ≤ M)
    (hM : M ≤ 21) (hy : t * r < y) : |excess M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / t - r)) := by
  have ht := ht ▸ first_time.1
  have hR : (25 : ℝ) ≤ r :=
    calc (25 : ℝ) ≤ 2.3 ^ 4 := by norm_num
      _ ≤ ((51 / 50) ^ 43) ^ 4 := pow_le_pow_left₀ (by norm_num) (by norm_num) 4
      _ = _ := by rw [← pow_mul, hr]; rfl
  have h90 : (3 : ℝ) * 25 ≤ t * r := mul_le_mul ht hR (by norm_num) (by linarith)
  have h30 : (2.7 : ℝ) ^ 25 ≤ Real.exp 25 := by
    rw [show Real.exp 25 = Real.exp 1 ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 25
  have h1 : y / t ≤ y := div_le_self (by linarith) (by linarith)
  have h2 : Real.exp (25 - y) ≤ Real.exp (-(y / t - r)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (25 - y) = Real.exp 25 * Real.exp (-y) := by rw [← Real.exp_add]; ring_nf
  refine (legendre_core M y hM0 hM (by linarith)).trans ?_
  have := Real.exp_pos (-y)
  have h4 : 1024 * Real.exp (-y) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690)) ≤ 4320 * Real.exp (-y) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  calc _ ≤ 4320 * Real.exp (-y) := h4
    _ ≤ 1 / 10 ^ 6 * (Real.exp 25 * Real.exp (-y)) := by nlinarith [show (4320 : ℝ) * 10 ^ 6 ≤ (2.7 : ℝ) ^ 25 by norm_num]
    _ ≤ _ := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- `k` is below every prime factor of `m`. -/
def smallFree (k m : ℕ) : Bool := (List.range (k + 1)).all fun p => !decide p.Prime || m % p != 0

/-- The sum of `1/m`, `5 ≤ m ≤ 21`, with no prime factor `≤ k`. -/
def blockSum (k : ℕ) : ℚ := ∑ m ∈ (Icc (5 : ℕ) 21).filter (fun m => smallFree k m = true), 1 / (m : ℚ)

/-- `ρ_k` as a fraction. -/
def rhoFrac (k : ℕ) : ℚ := ∏ p ∈ (range (k + 1)).filter Nat.Prime, (1 - 1 / (p : ℚ))

def block_le_rho : ∀ k < 22, blockSum k ≤ 173 / 50 * rhoFrac k := by decide +kernel

/-- For `x ∈ [16, 22)` and `0 ≤ M ≤ 21`: `H ≤ 3.46 ρ_M`. -/
lemma block_bound (M x : ℝ) (hM0 : 0 ≤ M) (hM : M ≤ 21) (hx1 : 16 ≤ x) (hx2 : x < 22) :
    roughSum M x ≤ 173 / 50 * primeProduct ⌊M⌋₊ := by
  have hk : ⌊M⌋₊ < 22 := by
    have := Nat.floor_le_of_le (n := 21) (a := M) (by exact_mod_cast hM); omega
  have h1 : roughSum M x ≤ (blockSum ⌊M⌋₊ : ℝ) := by
    unfold roughSum blockSum
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hm
      have h6 : (4 : ℝ) < m := by linarith
      have h6' : 4 < m := by exact_mod_cast h6
      have h7 : ⌊x⌋₊ < 22 := (Nat.floor_lt (by linarith)).2 (by exact_mod_cast hx2)
      refine ⟨⟨by omega, by omega⟩, List.all_eq_true.2 fun p hp => ?_⟩
      have hp := List.mem_range.1 hp
      by_cases hpp : p.Prime
      · have hnd : ¬ p ∣ m := fun hpd => by
          have := h5 p hpp hpd
          have h8 : (p : ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 hp
          linarith [Nat.floor_le hM0]
        simp [hpp, Nat.dvd_iff_mod_eq_zero] at hnd ⊢
        exact hnd
      · simp [hpp]
    · intros; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 (block_le_rho _ hk)
  have h3 : (rhoFrac ⌊M⌋₊ : ℝ) = primeProduct ⌊M⌋₊ := by unfold rhoFrac primeProduct; push_cast; rfl
  push_cast at h2
  rw [h3] at h2; linarith

-- The upper bound 3/2 on the diagonal cell of the first row.
/-- The diagonal cell of the first row: `y ∈ (t_0/q, t_0]`, `0 ≤ M ≤ 21`: `D ≤ 3/2`. (`t`, `q` are variables, as in the
tail: a strict `<` on closed real numbers breaks a linter.) -/
def first_row_diag (t q M y : ℝ) (ht : t = OneGrid.gridTime 0) (hq : q = 51 / 50) (hM0 : 0 ≤ M) (hM : M ≤ 21)
    (hy1 : t / q < y) (hy2 : y ≤ t) : excess M (Real.exp y) ≤ 3 / 2 := by
  have hf := first_time
  rw [← ht] at hf
  obtain ⟨t1, t2, t3⟩ := hf
  subst hq
  have e3 := exp_three
  have h : Real.exp y = Real.exp 3 * Real.exp (y - 3) := by rw [← Real.exp_add]; ring_nf
  have a1 := Real.add_one_le_exp (y - 3)
  have a2 : Real.exp (y - 3) ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 (by linarith)
  have a3 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 20) (by norm_num) (by norm_num)
  have hx1 : 16 ≤ Real.exp y := by rw [h]; nlinarith
  have hx2 : Real.exp y < 22 := by rw [h]; norm_num at a3; nlinarith [Real.exp_pos (y - 3)]
  have hb := block_bound M _ hM0 hM hx1 hx2
  have hL := log_four_low
  have hρ := primeProduct_pos ⌊M⌋₊
  have hLρ : 0 < Real.log 4 * primeProduct ⌊M⌋₊ := mul_pos (by linarith) hρ
  have : roughSum M (Real.exp y) / (Real.log 4 * primeProduct ⌊M⌋₊) ≤ 5 / 2 := by
    rw [div_le_iff₀ hLρ]; nlinarith [mul_le_mul_of_nonneg_right hL hρ.le]
  unfold excess; linarith

end FirstRow
end

section -- GeoRowRule
-- The constants and small tools of the rule that makes each row of the one-grid table from the row before.

/-!
Small tools of the one-grid table: the constants, the sub-cells `firstSubCells n .. lastSubCells n` of each cell and `forceL`.
-/

namespace RowRule
open GreedyCover (force)

-- The number 10^10, the unit in which the table stores its bounds.
def boundUnit : ℕ := 10 ^ 10
-- The number 10^8, the unit in which the ratios of the rows are stored.
def ratioUnit : ℕ := 10 ^ 8

-- Reads entry n of a list packed into one number, 36 bits for each entry.
/-- field `n` of a packed row. -/
def entryAt (x : ℕ) (n : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 36 n)) 68719476735

/-- The number whose field `n`, for `n ≤ 172`, is the least `m` at which `below n m` is false, when this
value rises by at most 3 from one cell to the next. Only the kernel should work it out. -/
def risingT (below : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, t => t
  | k + 1, n, m, t =>
    force (m + (List.range 3).countP fun j => below n (m + j)) fun m =>
    force (t + m <<< (36 * n)) fun t => force (n + 1) fun n => risingT below k n m t

-- The packed list of the first sub-cell of each cell of a row.
/-- The first sub-cell of cell `n`: the least `m` with `q ^ (n-1) - 1 < q ^ m`, where `q = 51/50`. -/
def firstSubCells : ℕ := risingT
  (fun n m => decide (51 ^ m * 50 ^ (n - 1) ≤ (51 ^ (n - 1) - 50 ^ (n - 1)) * 50 ^ m)) 173 0 0 0

-- The packed list of the last sub-cell of each cell of a row.
/-- The last sub-cell of cell `n`: the least `m` with `q ^ n - 1 / q ≤ q ^ m`, where `q = 51/50`. -/
def lastSubCells : ℕ := risingT
  (fun n m => decide (51 ^ (m + 1) * 50 ^ n < (51 ^ (n + 1) - 50 ^ (n + 1)) * 50 ^ m)) 173 0 0 0

-- Tells whether cell n is so narrow that its lower bound also uses the exact value.
def isSmallCell (n : ℕ) : Bool := decide (50 * 51 ^ n < 101 * 50 ^ n)

-- Computes every number of a list before it passes the list on.
/-- `k l`, with every number of the list `l` computed first. -/
def forceL {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => force a fun a => forceL l fun l => k (a :: l)

-- Computing a list first does not change the result.
theorem forceL_eq {α : Type} (l : List ℕ) : ∀ k : List ℕ → α, forceL l k = k l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => exact fun k => (GreedyCover.force_eq _ _).trans (ih _)

end RowRule
end

section -- PrimeRatioList
-- The list of the 95 ratios of prime products between the grid levels, with the proof of rows 1 to 68.

/-! The list of the 95 prime ratios between the levels of the one grid, and the proof of rows 1..68: the kernel multiplies
an upper value of `p/(p-1)` over every prime between two levels. -/

open Real Finset
open GreedyCover (force force_eq)
namespace OneGrid

-- The stored ratios of prime products between neighbouring grid levels, in units of 10^-8.
/-- The prime ratios of the one grid in units of `10^-8`: entry `a` (counted from 1) bounds the step from level `a-1` to
level `a`. Entries 1..68 are proved below; entries 69..95 are only listed here and are proved elsewhere from the analytic lemma. -/
def primeRatioSteps : List ℕ := [1,4545455,1,1,1,3571429,3333334,1,2777778,2500001,2380953,2173914,1,1923077,1724138,1666667,2965368,1388889,2517199,1136364,2052084,2876862,892858,1568987,1465261,2626115,2321086,2078408,928786,2167493,2299858,1715241,1827753,1904892,2164080,1927104,1516019,2347067,1914395,1929886,1918150,2158290,1794964,1933514,2068204,1891512,1962016,1897295,2088154,1998746,2033879,1932722,1946678,2010751,1940920,2074730,1919435,2019844,1993977,1992129,2000658,1980569,1989535,2002021,1999137,1997890,1995639,1993003,4317780,3869290,3509900,3222890,2994510,2813450,2670410,2557820,2469480,2400390,2346490,2304530,2271890,2246510,2226740,2211280,2199140,2189510,2181790,2175520,2170330,2165960,2162190,2158880,2155920,2153210,2150690]

/-- The least common multiple of `1..k`; a number is prime if it is coprime to it and lies between `k` and `k^2`. -/
def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (lcmUpTo k) (k+1)

/-- Multiply `r` by an upper value of `m/(m-1)` for the `k` odd numbers `m` after `n` that are coprime to `P`. -/
def ratioUp (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k+1, n, r => force (n+2) fun n =>
      force (bif Nat.beq (Nat.gcd n P) 1 then r * n / (n-1) + 1 else r) (ratioUp P k n)

private lemma coprime_lcm (p : ℕ) (hp : p.Prime) : ∀ k < p, Nat.Coprime p (lcmUpTo k) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.coprime_one_right p
  | succ k ih =>
    intro h
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      ((ih (by omega)).mul_right (Nat.coprime_of_lt_prime k.succ_ne_zero h hp))

private lemma not_prime_even (m : ℕ) (h : m % 2 = 0) (h4 : 4 ≤ m) : ¬ m.Prime := fun hp => by
  rcases hp.eq_two_or_odd with h | h <;> omega

private lemma ratio_up_bound (P l : ℕ) (hP : ∀ p : ℕ, p.Prime → l < p → Nat.Coprime p P) :
    ∀ (k n r : ℕ) (S : Finset ℕ), n % 2 = 1 → 3 ≤ n → l ≤ n + 1 → (∀ p ∈ S, p.Prime ∧ n+1 < p ∧ p ≤ n + 2*k) →
    (r : ℝ) * ∏ p ∈ S, (p : ℝ) / (p-1) ≤ ratioUp P k n r := by
  intro k
  induction k with
  | zero =>
    intro n r S _ _ _ hS
    rw [eq_empty_of_forall_notMem (s := S) fun p hp => by have := hS p hp; omega]
    simp [ratioUp]
  | succ k ih =>
    intro n r S hn h3 hl hS
    rw [ratioUp, force_eq, force_eq]
    refine le_trans ?_ (ih (n+2) _ (S.erase (n+2)) (by omega) (by omega) (by omega) fun p hp => ?_)
    swap
    · obtain ⟨ne, hp⟩ := mem_erase.1 hp
      have := hS p hp
      have : p ≠ n+3 := fun e => not_prime_even p (by omega) (by omega) this.1
      exact ⟨(hS p hp).1, by omega, by omega⟩
    have pos : 0 ≤ ∏ p ∈ S.erase (n+2), (p : ℝ) / (p-1) := prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p (mem_of_mem_erase hp)).1.one_le
      exact div_nonneg p.cast_nonneg (by linarith)
    by_cases h : n+2 ∈ S
    · rw [← mul_prod_erase S _ h, ← mul_assoc, show Nat.gcd (n+2) P = 1 from hP _ (hS _ h).1 (by omega)]
      refine mul_le_mul_of_nonneg_right ?_ pos
      have d := Nat.lt_floor_add_one (((r * (n+2) : ℕ) : ℝ) / (n+1 : ℕ))
      rw [Nat.floor_div_eq_div] at d
      have e : ((n+2 : ℕ) : ℝ) - 1 = (n+1 : ℕ) := by push_cast; ring
      rw [e, ← mul_div_assoc, ← Nat.cast_mul]
      exact d.le.trans_eq (Nat.cast_add_one _).symm
    · rw [erase_eq_of_notMem h] at pos ⊢
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) pos
      cases Nat.beq (Nat.gcd (n+2) P) 1
      · exact le_rfl
      · have : r ≤ r * (n+2) / (n+2-1) :=
          (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_left _ (by omega))
        exact this.trans (Nat.le_succ _)

/-- The check of one row: the odd numbers between two levels, started at `10^14`, stay below the listed ratio. -/
def ratioRowOk (a : ℕ) : Bool :=
  force (gridLevel (a-1)) fun l => force (gridLevel a) fun h => force (l - 1 + l % 2) fun n =>
    Nat.ble 4 l &&
      Nat.ble (ratioUp (lcmUpTo (min l 360)) ((h - n) / 2) n (10^14)) (10^14 + 10^6 * primeRatioSteps.getD (a-1) 0)

private def rows_ok : ∀ i < 68, ratioRowOk (i+1) = true := by
  decide +kernel

-- The stored ratios hold for the rows 1 to 68.
/-- For every step up to 68 the product of `p/(p-1)` over the primes between two neighbouring levels of the grid is at
most `1 + (entry a)/10^8`. -/
theorem prime_ratio_rows (a : ℕ) (h1 : 1 ≤ a) (h68 : a ≤ 68) :
    ∏ p ∈ (Ioc ⌊exp (gridTime (a-1))⌋₊ ⌊exp (gridTime a)⌋₊).filter Nat.Prime, (p : ℝ) / (p-1)
      ≤ 1 + (primeRatioSteps.getD (a-1) 0 : ℝ) / 10^8 := by
  rw [grid_level_eq a h68, grid_level_eq (a-1) (by omega)]
  have c := rows_ok (a-1) (by omega)
  rw [show a-1+1 = a by omega] at c
  simp only [ratioRowOk, force_eq, Bool.and_eq_true, Nat.ble_eq] at c
  obtain ⟨c4, c⟩ := c
  set l := gridLevel (a-1)
  have hb := ratio_up_bound (lcmUpTo (min l 360)) l
    (fun p hp hlp => coprime_lcm p hp _ ((min_le_left _ _).trans_lt hlp)) ((gridLevel a - (l - 1 + l % 2)) / 2)
    (l - 1 + l % 2) (10^14) ((Ioc l (gridLevel a)).filter Nat.Prime) (by omega) (by omega) (by omega) fun p hp => by
      rw [mem_filter, mem_Ioc] at hp
      have : p ≠ l - 1 + l % 2 + 1 := fun e => not_prime_even p (by omega) (by omega) hp.2
      have : p ≠ l - 1 + l % 2 + 2 * ((gridLevel a - (l - 1 + l % 2)) / 2) + 1 := fun e =>
        not_prime_even p (by omega) (by omega) hp.2
      exact ⟨hp.2, by omega, by omega⟩
  have := hb.trans (Nat.cast_le.2 c)
  push_cast at this
  linarith

end OneGrid
end

section -- OneGridTable
-- The table of the one geometric grid, made from its first row by the cell rule, and the checks that it passes.

/-!
The table of the one geometric grid, rows `a = 0 .. 107`, made from its first row by the cell rule; nothing is stored.
A row is one number: 174 upper bounds, then 174 lower bounds, in fields of 40 bits (units `10^-10`). The last row `S`
is the cell by cell maximum of the rows `95 .. 107`, raised by sweeps until it follows itself.
-/

namespace OneGridTable
open GreedyCover (force)
open RowRule (boundUnit ratioUnit firstSubCells lastSubCells)

-- Reads field n of a packed row: upper bounds first, then lower bounds.
/-- Field `n` of a packed row: the upper bound of cell `n` is field `n`, the lower bound is field `174 + n`. -/
def field (x n : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 40 n)) 1099511627775

-- The greatest field that the sub-cells of one cell ask for.
/-- The greatest field that the sub-cells `lo .. hi` of cell `n` ask for, from field `o + lo` on (`o = 0`: upper
bounds, `o = 174`: lower bounds). The fields fall from cell 1 on (`falls`), so the first two are enough. -/
def widest (x o n : ℕ) : ℕ := force (RowRule.entryAt firstSubCells n) fun lo => force (RowRule.entryAt lastSubCells n) fun hi =>
  max (if lo ≤ hi then field x (o + lo) else 0) (if lo < hi then field x (o + lo + 1) else 0)

-- The greatest lower bound field that one cell asks for, with the exact part of small cells.
/-- The same for the lower bounds, with the exact part of the small cells. -/
def widestLow (x n : ℕ) : ℕ := max (widest x 174 n) (if RowRule.isSmallCell n then boundUnit else 0)

/-- The two ends of every row: the diagonal cell and the tail cell. -/
def ends : ℕ := 15 * 10 ^ 9 + 10 ^ 4 <<< (40 * 173) + boundUnit <<< (40 * 174) + 10 ^ 4 <<< (40 * 347)

/-- The bound of the first row from Legendre's formula, in units `10^-10` (`e` bounds `10^30 exp y`). -/
def legendreBound (e : ℕ) : ℕ := 1024 * 10 ^ 30 * 10 ^ 10 * 9699690 * 10 ^ 10 / (e * 13862943606 * 1658880) + 1

/-- The plain bound of the first row, from `H ≤ log 4 + 4/x`. -/
def plainBound (e : ℕ) : ℕ := (10 ^ 10 + 4 * 10 ^ 30 * 10 ^ 20 / (e * 13862943606) + 1) * 9699690 / 1658880 + 1 - 10 ^ 10

-- The upper bound of one cell of the first row.
/-- Upper bound of cell `k + 1` of the first row. -/
def firstUpper (k : ℕ) : ℕ := force (OneGrid.expLow (20 * 51 ^ k * 50 ^ 95) (50 ^ k * 51 ^ 95)) fun e =>
  max (min (legendreBound e) (plainBound e)) 10000

-- The lower bound of one cell of the first row.
/-- Lower bound of cell `k + 1` of the first row. -/
def firstLower (k : ℕ) : ℕ := force (OneGrid.expLow (20 * 51 ^ k * 50 ^ 95) (50 ^ k * 51 ^ 95)) fun e =>
  max (min (legendreBound e) boundUnit) 10000

def firstRow : ℕ := (List.range 172).foldl (fun t k => force t fun t =>
  t + firstUpper k <<< (40 * (k + 1)) + firstLower k <<< (40 * (k + 175))) ends

/-- `min boundUnit v`, with one comparison. -/
def cap (v : ℕ) : ℕ := Bool.rec boundUnit v (Nat.ble v boundUnit)

/-- The two fields of cell `n` of the next row, as one number. `x` is the part of the next row from the first
sub-cell of `n` on: its lowest field is an upper bound, the field 174 places up a lower bound. Rows fall, so the
other sub-cells give no more. -/
def newCell (m r s n x : ℕ) : ℕ :=
  Nat.add
    (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add ratioUnit r) (field s (Nat.succ n)))
      (Nat.mul r (Bool.rec (field x 174) boundUnit (Nat.ble n 35)))) ratioUnit))
    (Nat.shiftLeft (Bool.rec boundUnit (cap (Nat.succ (Nat.div (Nat.add (Nat.mul (Nat.add ratioUnit r) (field s (Nat.add 175 n)))
      (Nat.mul r (field x 0))) ratioUnit))) (Nat.ble m n)) 6960)

/-- The next row after `s`, with ratio `1 + r / 10^8`; lower bounds below cell `m` are trivial. Each field is the least
value that its cell asks for, and is worked out from fields that are already final. The kernel copies the text of a
loop body at each use and keeps the results, so this loop has plain `Nat` operations, no `force` and no list. -/
def stepRow (m r s : ℕ) : ℕ :=
  Nat.rec (fun _ t => t)
    (fun _ next n t => next (Nat.succ n) (Nat.add t (Nat.shiftLeft
      (newCell m r s n (Nat.shiftRight t (Nat.mul 40 (RowRule.entryAt firstSubCells n)))) (Nat.mul 40 n)))) 172 1 ends

/-- The ratios of the rows `96 .. 107`, in units `10^-8`. -/
def lastRatios : List ℕ := [2148340, 2146250, 2144200, 2142190, 2140210, 2138280, 2136390, 2134530, 2132710, 2130930, 2129180, 2127460]

-- The stored ratio of the step from one row to the next.
/-- The ratio of the step from row `a - 1` to row `a`. -/
def ratioAt (a : ℕ) : ℕ := if a ≤ 95 then OneGrid.primeRatioSteps.getD (a - 1) 0 else lastRatios.getD (a - 96) 0

-- The first cell of a row where the lower bounds start to count.
/-- Where the lower bounds start to count in row `a`. -/
def startAt (a : ℕ) : ℕ := if a ≤ 95 then 40 else 5

def rowsFrom : ℕ → ℕ → ℕ → List ℕ
  | 0, _, t => [t]
  | n + 1, a, t => t :: force (stepRow (startAt (a + 1)) (ratioAt (a + 1)) t) (rowsFrom n (a + 1))

/-- The rows `0 .. 107`. -/
def rows : List ℕ := rowsFrom 107 0 firstRow

-- Row a of the computed table.
def rowAt (a : ℕ) : ℕ := rows.getD a 0

def cellMax (R : List ℕ) : ℕ := (List.range 348).foldl (fun t n => force t fun t =>
  t + (R.foldl (fun a x => max a (field x n)) 0) <<< (40 * n)) 0

def raise (t i v : ℕ) : ℕ := t + (v - field t i) <<< (40 * i)

/-- One sweep in place from right to left with the last ratio. -/
def sweep (t : ℕ) : ℕ := (List.range 172).reverse.foldl (fun t k => force t fun t =>
  force (raise t (k + 1) (((ratioUnit + 2125780) * field t (k + 2) + 2125780 * widestLow t (k + 1)) / ratioUnit + 1)) fun t =>
  raise t (k + 175) (min boundUnit (((ratioUnit + 2125780) * field t (k + 176) + 2125780 * widest t 0 (k + 1)) / ratioUnit + 1))) t

/-- The last row `S`: the cell maximum of the rows `95 ..`, 6 sweeps, one jump on as far as the last sweep moved
(the sweeps only raise), and 2 sweeps. Only the checks below count, not how `S` was found. -/
def lastRow (R : List ℕ) : ℕ :=
  force ((List.range 6).foldl (fun t _ => force t sweep) (cellMax (R.drop 95))) fun a =>
  force (sweep a) fun b => (List.range 2).foldl (fun t _ => force t sweep) (b + 4 * (b - a))

-- The check of the cell rule for the step from one row to the next.
/-- The cell rule for the step from row `s` to row `t`. It adds and multiplies with `Nat.add` and `Nat.mul`, which the
kernel reaches with fewer steps than `+` and `*`. -/
def cellRule (m r s t : ℕ) : Bool := (List.range 172).all fun k =>
  decide (Nat.add (Nat.mul (ratioUnit + r) (field s (k + 2))) (Nat.mul r (widestLow t (k + 1))) ≤ Nat.mul ratioUnit (field t (k + 1))) &&
  (decide (field t (k + 175) = boundUnit) || (decide (m ≤ k + 1) &&
    decide (Nat.add (Nat.mul (ratioUnit + r) (field s (k + 176))) (Nat.mul r (widest t 0 (k + 1))) ≤ Nat.mul ratioUnit (field t (k + 175)))))

-- The check of the two ends of a row.
def edgesOK (x : ℕ) : Bool := decide (field x 0 = 15 * 10 ^ 9) && decide (field x 174 = boundUnit) &&
  decide (field x 173 = 10 ^ 4) && decide (field x 347 = 10 ^ 4) && decide (field x 171 ≤ 30000) &&
  decide (field x 172 ≤ 30000) && decide (field x 345 ≤ 30000) && decide (field x 346 ≤ 30000)

-- The check that the fields of a row fall from cell 1 on.
/-- The fields of a row fall from cell 1 on, in both halves. -/
def falls (x : ℕ) : Bool := (List.range 171).all fun j =>
  Nat.ble (field x (j + 2)) (field x (j + 1)) && Nat.ble (field x (j + 176)) (field x (j + 175))

-- The check that one row is field by field at most another row.
def noLarger (x y : ℕ) : Bool := (List.range 348).all fun n => decide (field x n ≤ field y n)

-- The integral of the step function that a row gives above 21/5.
def stepIntegral (S : ℕ) : ℚ := ∑ j ∈ Finset.Ico 72 173,
  (((field S j : ℚ) - (field S (j + 1) : ℚ)) / 10 ^ 10) * (((51 : ℚ) / 50) ^ (j + 1) - 21 / 5)


-- All checks that the closed last row has to pass.
def lastFacts (S : ℕ) : Bool := cellRule 5 2125780 S S && edgesOK S && decide (field S 72 ≤ 10 ^ 9) &&
  falls S &&
  (List.range 102).all (fun j => decide (100 * field S (246 + j) ≤ 364 * field S (72 + j))) &&
  decide (stepIntegral S ≤ 3486 / 100000)

def rulesIn (R : List ℕ) (lo n : ℕ) : Bool := (List.range n).all fun i =>
  cellRule (startAt (lo + i + 1)) (ratioAt (lo + i + 1)) (R.getD (lo + i) 0) (R.getD (lo + i + 1) 0)

def firstOK (R : List ℕ) : Bool := (List.range 172).all fun k =>
  decide (field (R.getD 0 0) (k + 1) = firstUpper k) && decide (field (R.getD 0 0) (k + 175) = firstLower k)

-- con-ron, this theorem alone: 4,410 MiB with the former `stepRow`, 2,300 MiB now.
def first_half : RowRule.forceL rows (fun R => rulesIn R 0 54 && firstOK R && (List.range 108).all fun i => edgesOK (R.getD i 0) && falls (R.getD i 0)) = true := by
  decide +kernel

-- The rows from 55 on and the last row share one computation of `rows`; con-ron, this theorem alone: 2,225 MiB.
def second_half : RowRule.forceL rows (fun R => rulesIn R 54 53 && force (lastRow R) fun S =>
    lastFacts S && (List.range 13).all fun i => noLarger (R.getD (95 + i) 0) S) = true := by decide +kernel

-- The closed last row of the table, which serves all rows from 95 on.
/-- The last row `S` of the table. -/
def finalRow : ℕ := lastRow rows

theorem on_rows {p : List ℕ → Bool} (h : RowRule.forceL rows p = true) : p rows := by
  rwa [RowRule.forceL_eq] at h

-- The first row of the computed table has the values of its formula.
/-- The first row has the fields of its formula, and every row has its two ends and falls. -/
theorem first_row_cells (k : ℕ) (hk : k < 172) :
    field (rowAt 0) (k + 1) = firstUpper k ∧ field (rowAt 0) (k + 175) = firstLower k := by
  have h := on_rows first_half
  simp only [Bool.and_eq_true, firstOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.2 k hk

-- Every computed row has its two ends and falls.
theorem row_ends (a : ℕ) (ha : a ≤ 107) : edgesOK (rowAt a) = true ∧ falls (rowAt a) = true := by
  have h := on_rows first_half
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.2 a (by omega)

-- Every step of the computed table obeys the cell rule.
/-- The cell rule for every step `a - 1 → a`, `a = 1 .. 107`. -/
theorem cell_rule (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 107) :
    cellRule (startAt a) (ratioAt a) (rowAt (a - 1)) (rowAt a) = true := by
  have ha := on_rows first_half
  have hb := on_rows second_half
  simp only [Bool.and_eq_true, rulesIn, List.all_eq_true, List.mem_range] at ha hb
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  by_cases hc : b < 54
  · simpa [rowAt] using ha.1.1 b hc
  · obtain ⟨c, rfl⟩ : ∃ c, b = 54 + c := ⟨b - 54, by omega⟩
    have := hb.1 c (by omega)
    simpa [rowAt, show 54 + c + 1 = 54 + (c + 1) by omega, Nat.add_assoc] using this

-- The closed last row passes its checks and covers every row from 95 on.
/-- Every row from 95 on is cell by cell below `S`, and `S` is closed, falls, has `S(72) ≤ .1`, `100 L ≤ 364 U` from
cell 72 on, and its step integral is at most `.03486`. -/
theorem last_row_facts : lastFacts finalRow = true ∧ ∀ a, 95 ≤ a → a ≤ 107 → noLarger (rowAt a) finalRow = true := by
  have h := on_rows second_half
  simp only [GreedyCover.force_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨h.2.1, fun a h1 h2 => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = 95 + i := ⟨a - 95, by omega⟩
  exact h.2.2 i (by omega)

-- In a falling row every field of the window of a cell is at most the greatest one.
/-- In a row that falls from cell 1 on, every field of the window of cell `n` is at most `widest`. -/
theorem window_le (x o n j : ℕ) (hx : ∀ i, 1 ≤ i → i < 172 → field x (o + i + 1) ≤ field x (o + i))
    (h1 : RowRule.entryAt firstSubCells n ≤ j) (h2 : j ≤ RowRule.entryAt lastSubCells n) (h3 : j ≤ 172) : field x (o + j) ≤ widest x o n := by
  simp only [widest, GreedyCover.force_eq]
  generalize RowRule.entryAt firstSubCells n = lo at *
  generalize RowRule.entryAt lastSubCells n = hi at *
  have key : ∀ d, lo + 1 + d ≤ 172 → field x (o + (lo + 1 + d)) ≤ field x (o + (lo + 1)) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      have e : o + (lo + 1 + (d + 1)) = o + (lo + 1 + d) + 1 := by omega
      rw [e]
      exact le_trans (hx _ (by omega) (by omega)) (ih (by omega))
  rcases Nat.eq_or_lt_of_le h1 with rfl | h
  · simp [h2]
  · obtain ⟨d, rfl⟩ : ∃ d, j = lo + 1 + d := ⟨j - lo - 1, by omega⟩
    have := key d h3
    simp only [show lo ≤ hi by omega, show lo < hi by omega, ite_true]
    exact le_max_of_le_right (by simpa [Nat.add_assoc] using this)

end OneGridTable
end

section -- GridStart
-- Row zero of the one grid: its cell bounds and its tail bound, from the first-row formula.

/-!
Row 0 of the one grid (`t_0 = gridTime 0 = 3.0479`): the bounds of the cells 0 to 172 and the tail bound `RowTail 0`,
from the first row of Legendre's formula (`FirstRow`) and the table of `OneGridTable`. In row 0 the levels are `M = ⌊exp t_0⌋ ≤ 21`.
-/

namespace OneGrid

-- The level of row zero is at most 21.
set_option maxRecDepth 999 in
/-- `⌊exp t_0⌋ ≤ 21`. -/
lemma floor_row_zero : rowLevel 0 ≤ 21 := by
  obtain ⟨t, ht⟩ : ∃ t, t = gridTime 0 := ⟨_, rfl⟩
  obtain ⟨h1, h2, -⟩ := FirstRow.first_time
  rw [← ht] at h1 h2
  unfold rowLevel; rw [← ht]
  have e3 := FirstRow.exp_three
  have h : Real.exp t = Real.exp 3 * Real.exp (t - 3) := by rw [← Real.exp_add]; ring_nf
  have a2 : Real.exp (t - 3) ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 (by linarith)
  have a3 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 20) (by norm_num) (by norm_num)
  have hx : Real.exp t < 22 := by
    rw [h]; norm_num at a3; nlinarith [Real.exp_pos (t - 3)]
  have := (Nat.floor_lt (Real.exp_pos t).le).2 (show Real.exp t < ((22 : ℕ) : ℝ) by exact_mod_cast hx)
  omega

lemma row_zero_level (M : ℝ) (h1 : rowLevel 0 ≤ M) (h2 : M ≤ rowLevel 0) : 0 ≤ M ∧ M ≤ 21 :=
  ⟨h1.trans' (Nat.cast_nonneg _), h2.trans (by exact_mod_cast floor_row_zero)⟩

def exp_low_pos : ∀ k < 172, 0 < expLow (20 * 51 ^ k * 50 ^ 95) (50 ^ k * 51 ^ 95) := by decide +kernel

-- The table values of row zero bound the excess on each of its cells.
set_option maxRecDepth 999 in
/-- Cell `k + 1` of row 0: the values of the table (units `10^-10`) bound `D`. -/
theorem first_row_bounds (k : ℕ) (hk : k < 172) :
    OnCell 0 (k + 1) fun M y =>
      -((OneGridTable.field (OneGridTable.rowAt 0) (k + 175) : ℝ) / 10 ^ 10) ≤ excess M (Real.exp y) ∧
        excess M (Real.exp y) ≤ (OneGridTable.field (OneGridTable.rowAt 0) (k + 1) : ℝ) / 10 ^ 10 := by
  intro M y hM1 hM2 hy1 _
  obtain ⟨hu, hl⟩ := OneGridTable.first_row_cells k hk
  obtain ⟨hM0, hM⟩ := row_zero_level M hM1 hM2
  have hk1 : gridTime 0 * gridQ ^ k ≤ y := by rw [mul_pow_succ_div] at hy1; exact hy1.le
  have hp : (20 * 51 ^ k * 50 ^ 95 : ℕ) / ((50 ^ k * 51 ^ 95 : ℕ) : ℝ) = gridTime 0 * gridQ ^ k := by
    have key : ∀ a b A B : ℝ, 0 < b → 0 < A → 0 < B → 20 * a * B / (b * A) = 20 / (A / B) * (a / b) := by
      intro a b A B hb hA hB
      field_simp
    unfold gridTime gridQ
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_zero, mul_one]
    rw [div_pow 51 50 95, div_pow 51 50 k]
    exact key _ _ _ _ (by positivity) (by positivity) (by positivity)
  have he : (expLow (20 * 51 ^ k * 50 ^ 95) (50 ^ k * 51 ^ 95) : ℝ) ≤ 10 ^ 30 * Real.exp y := by
    refine (exp_low_le _ _).trans ?_
    rw [hp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hk1) (by norm_num)
  have ht : gridTime 0 ≤ y := by
    refine le_trans ?_ hk1
    have : 1 ≤ gridQ ^ k := one_le_pow₀ (by unfold gridQ; norm_num)
    nlinarith [gridTime_pos 0]
  have := FirstRow.first_row_table _ M y (exp_low_pos k hk) he hM0 hM ht
  rw [hu, hl]
  simp only [OneGridTable.firstUpper, OneGridTable.firstLower, GreedyCover.force_eq]
  exact ⟨this.2, this.1⟩

-- On the diagonal cell of row zero the excess lies between -1 and 3/2.
set_option maxRecDepth 999 in
/-- The diagonal cell of row 0: `-1 ≤ D ≤ 3/2`. -/
theorem first_row_zero : OnCell 0 0 fun M y => -1 ≤ excess M (Real.exp y) ∧ excess M (Real.exp y) ≤ 3 / 2 := by
  intro M y hM1 hM2 hy1 hy2
  obtain ⟨hM0, hM⟩ := row_zero_level M hM1 hM2
  rw [pow_zero, mul_one] at hy1 hy2
  exact ⟨FirstRow.excess_ge_neg_one M _, FirstRow.first_row_diag _ gridQ M y rfl rfl hM0 hM hy1 hy2⟩

set_option maxRecDepth 999 in
lemma first_row_tail_gen (c : ℝ) (hc : c = gridQ ^ 172) : RowTailFrom c 0 := by
  intro M y hM1 hM2 hy
  obtain ⟨hM0, hM⟩ := row_zero_level M hM1 hM2
  exact FirstRow.first_row_tail _ c M y rfl hc hM0 hM hy

-- Row zero has the tail bound.
/-- The tail of row 0. -/
theorem first_row_tail_bound : RowTail 0 := first_row_tail_gen _ rfl

end OneGrid
end

section -- GridPrimeRatio
-- A bound for the ratio of prime products over any real window from 100000 on.

/-!
# The ratio bound of the geometric grid
Proves `WindowRatio.primeProduct_window_ratio`: a bound for `ρ_{⌊x⌋} / ρ_{⌊y⌋}` on any real window `10^5 ≤ x ≤ y`.
-/

namespace WindowRatio

open Finset

-- ===== the ratio bound for any real window =====

-- A bound for the ratio of the prime products at two real levels from 100000 on.
/-- **GENERAL REAL WINDOW** (for node sequences that are not on the half-integer lattice, e.g. geometric nodes `t_i = q t_{i-1}`):
for `10^5 ≤ x ≤ y`:  `ρ_{⌊x⌋} ≤ exp((1 + 1/⌊x⌋) · (1.0105628 log(y/x) + .020786 + 1103 (3 + 2 log x)/x)/log x) · ρ_{⌊y⌋}`.
(`prime_sum_window`, then `primeProduct_ratio_le` with `n = ⌊x⌋`.) -/
theorem primeProduct_window_ratio (x y : ℝ) (hx : 100000 ≤ x) (hxy : x ≤ y) :
    primeProduct ⌊x⌋₊ ≤ Real.exp ((1 + 1 / (⌊x⌋₊ : ℝ)) *
        ((10105628 / 10000000 * Real.log (y / x) + 20786 / 1000000 + 1103 * (3 + 2 * Real.log x) / x) /
          Real.log x)) * primeProduct ⌊y⌋₊ := by
  have hmono : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hn : 100000 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  exact primeProduct_ratio_le ⌊x⌋₊ ⌊y⌋₊ ⌊x⌋₊ hmono (by omega) le_rfl _ (prime_sum_window hx hxy)

end WindowRatio
end

section -- OneGridUpperRatios
-- The ratios of prime products between the levels of the upper rows, and one statement for all 95 rows.

/-! The prime ratios of rows 69..95 of the one grid from the window bound with its error `1103 (3 + 2 log x)/x`, and one theorem
for all 95 rows in the form `ρ(N_(a-1)) ≤ (1 + entry a / 10^8) ρ(N_a)` with `N_a = ⌊exp (gridTime a)⌋`. -/

open Real Finset
open GreedyCover (force force_eq)
namespace OneGrid

/-- A bound for the exponent that the window bound gives for the step from level `i` to level `i+1` (`t = gridTime i`):
`(1 + 1/10^5) (1.0105628/50 + (.020786 + 1103 (3 + 2 t)/exp t) / t)`, with the computed lower bound of `exp t`. -/
def exponentBound (i : ℕ) : ℚ :=
  (1 + 1 / 100000) * (10105628 / 10000000 / 50 + (20786 / 1000000 + 1103 * (3 + 2 * (20 * 50 ^ (95 - i) / 51 ^ (95 - i))) *
    10 ^ 30 / expLow (20 * 50 ^ (95 - i)) (51 ^ (95 - i))) * 51 ^ (95 - i) / (20 * 50 ^ (95 - i)))

/-- The check of step `i`: the level is above `10^5`, the exponent is at most `1/10`, and the Taylor sum of `exp` of the
exponent stays within the listed entry. -/
def stepOk (i : ℕ) : Bool :=
  Nat.ble (10 ^ 35) (expLow (20 * 50 ^ (95 - i)) (51 ^ (95 - i))) && decide (exponentBound i ≤ 1 / 10) &&
    decide (1 + exponentBound i + exponentBound i ^ 2 / 2 + exponentBound i ^ 3 / 6 + exponentBound i ^ 4 / 10 ≤
      1 + (primeRatioSteps.getD i 0 : ℚ) / 10 ^ 8)

private def steps_ok : ∀ i < 27, stepOk (68 + i) = true := by decide +kernel

private lemma exp_small (X : ℝ) (h0 : 0 ≤ X) (h1 : X ≤ 1 / 10) : exp X ≤ 1 + X + X ^ 2 / 2 + X ^ 3 / 6 + X ^ 4 / 10 := by
  have hb := Real.exp_bound (x := X) (by rw [abs_of_nonneg h0]; linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_nonneg h0, Nat.factorial] at hb
  have := (abs_le.1 hb).2
  norm_num at this
  have : 0 ≤ X ^ 4 := by positivity
  linarith

private lemma grid_time_ratio (i : ℕ) (hi : i ≤ 95) :
    ((20 * 50 ^ (95 - i) : ℕ) : ℝ) / (51 ^ (95 - i) : ℕ) = gridTime i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  rw [gridTime, hk, Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [mul_comm (20 : ℝ) ((51/50)^i), mul_div_mul_left _ _ (by positivity), div_pow (51 : ℝ), div_div_eq_mul_div]

private lemma grid_time_succ (i : ℕ) : gridTime (i + 1) = gridTime i * (51 / 50) := by
  unfold gridTime; rw [pow_succ]; ring

private lemma grid_time_mono (i : ℕ) : gridTime i ≤ gridTime (i + 1) := by
  rw [grid_time_succ]
  generalize ht : gridTime i = t
  have : 0 ≤ t := by rw [← ht]; unfold gridTime; positivity
  linarith

/-- One step of rows 69..95: from the window bound and the computed check, with `i` the lower level. -/
private lemma step_bound (i : ℕ) (h68 : 68 ≤ i) (h94 : i ≤ 94) :
    primeProduct ⌊exp (gridTime i)⌋₊ ≤
      (1 + (primeRatioSteps.getD i 0 : ℝ) / 10 ^ 8) * primeProduct ⌊exp (gridTime (i + 1))⌋₊ := by
  have ok := steps_ok (i - 68) (by omega)
  rw [show 68 + (i - 68) = i by omega] at ok
  simp only [stepOk, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨hlev, hX1⟩, hP⟩ := ok
  have hp := grid_time_ratio i (by omega)
  have lo := exp_low_le (20 * 50 ^ (95 - i)) (51 ^ (95 - i))
  rw [hp] at lo
  rw [grid_time_succ]
  generalize gridTime i = t at *
  have t0 : 0 < t := by rw [← hp]; positivity
  have hx : 100000 ≤ exp t := by
    have : ((10 ^ 35 : ℕ) : ℝ) ≤ expLow (20 * 50 ^ (95 - i)) (51 ^ (95 - i)) := by exact_mod_cast hlev
    push_cast at this; linarith
  have hxy : exp t ≤ exp (t * (51 / 50)) := exp_le_exp.2 (by linarith)
  have g := WindowRatio.primeProduct_window_ratio _ _ hx hxy
  rw [Real.log_div (exp_pos _).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp] at g
  set r := expLow (20 * 50 ^ (95 - i)) (51 ^ (95 - i))
  have hrpos : (0 : ℝ) < r := by
    have : ((10 ^ 35 : ℕ) : ℝ) ≤ r := by exact_mod_cast hlev
    push_cast at this; linarith
  have hc : 1103 * (3 + 2 * t) / exp t ≤ 1103 * (3 + 2 * t) * 10 ^ 30 / r := by
    rw [div_le_div_iff₀ (exp_pos t) hrpos]
    nlinarith [exp_pos t]
  have hX : ((exponentBound i : ℚ) : ℝ) =
      (1 + 1 / 100000) * (10105628 / 10000000 / 50 + (20786 / 1000000 + 1103 * (3 + 2 * t) * 10 ^ 30 / r) / t) := by
    unfold exponentBound; push_cast at hp ⊢; rw [← hp, div_div_eq_mul_div]
  have hfl : (100000 : ℝ) ≤ ⌊exp t⌋₊ := by exact_mod_cast Nat.le_floor hx
  have hone : 1 + 1 / (⌊exp t⌋₊ : ℝ) ≤ 1 + 1 / 100000 := by
    have := one_div_le_one_div_of_le (by norm_num) hfl
    linarith
  have hin : (10105628 / 10000000 * (t * (51 / 50) - t) + 20786 / 1000000 + 1103 * (3 + 2 * t) / exp t) / t ≤
      10105628 / 10000000 / 50 + (20786 / 1000000 + 1103 * (3 + 2 * t) * 10 ^ 30 / r) / t := by
    have e : (10105628 / 10000000 * (t * (51 / 50) - t) + 20786 / 1000000 + 1103 * (3 + 2 * t) / exp t) / t =
        10105628 / 10000000 / 50 + (20786 / 1000000 + 1103 * (3 + 2 * t) / exp t) / t := by
      field_simp; ring
    rw [e]
    gcongr
  have hE := mul_le_mul hone hin
    (div_nonneg (by have : 0 ≤ 1103 * (3 + 2 * t) / exp t := by positivity
                    nlinarith) t0.le) (by positivity)
  rw [← hX] at hE
  have hX1' := (Rat.cast_le (K := ℝ)).2 hX1
  push_cast at hX1'
  have hP' := (Rat.cast_le (K := ℝ)).2 hP
  push_cast at hP'
  have hX0 : (0 : ℝ) ≤ ((exponentBound i : ℚ) : ℝ) := by rw [hX]; positivity
  refine g.trans (mul_le_mul_of_nonneg_right ?_ (primeProduct_pos _).le)
  exact (exp_le_exp.2 hE).trans ((exp_small _ hX0 hX1').trans hP')

-- The ratio of prime products between neighbouring levels, for all rows 1 to 95.
/-- For every step `a` from 1 to 95, `ρ(N_(a-1)) ≤ (1 + (entry a)/10^8) ρ(N_a)` with `N_a = ⌊exp (gridTime a)⌋`:
rows 1..68 from the exact products of `PrimeRatioList`, rows 69..95 from the window bound. -/
theorem prime_ratio_all (a : ℕ) (h1 : 1 ≤ a) (h95 : a ≤ 95) :
    primeProduct ⌊exp (gridTime (a - 1))⌋₊ ≤
      (1 + (primeRatioSteps.getD (a - 1) 0 : ℝ) / 10 ^ 8) * primeProduct ⌊exp (gridTime a)⌋₊ := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases h : 68 ≤ i
  · exact step_bound i h (by omega)
  have hle : ⌊exp (gridTime i)⌋₊ ≤ ⌊exp (gridTime (i + 1))⌋₊ :=
    Nat.floor_mono (exp_le_exp.2 (grid_time_mono i))
  have hr := prime_ratio_rows (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hr
  have hsp := primeProduct_split _ _ hle
  have hone : (∏ p ∈ (Ioc ⌊exp (gridTime i)⌋₊ ⌊exp (gridTime (i + 1))⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      ∏ p ∈ (Ioc ⌊exp (gridTime i)⌋₊ ⌊exp (gridTime (i + 1))⌋₊).filter Nat.Prime, (p : ℝ) / (p - 1) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  calc primeProduct ⌊exp (gridTime i)⌋₊ = primeProduct ⌊exp (gridTime (i + 1))⌋₊ *
        ∏ p ∈ (Ioc ⌊exp (gridTime i)⌋₊ ⌊exp (gridTime (i + 1))⌋₊).filter Nat.Prime, (p : ℝ) / (p - 1) := by
        rw [hsp, mul_assoc, hone, mul_one]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr (primeProduct_pos _).le

end OneGrid
end

section -- GridRowFacts
-- What the table of the one grid says in real numbers, for every row.

/-!
What the table of the one grid `t_a = OneGrid.gridTime a` says in real numbers, for every row `a`: the cell bounds,
the ratio of `ρ` from one row to the next, the diagonal cell and the numbers that the two cell steps ask for.
-/

namespace OneGrid
open Finset
open OneGridTable (field rowAt finalRow ratioAt startAt edgesOK falls noLarger cellRule widest widestLow)
noncomputable section

-- Row a of the table as one packed number, the closed last row for all later rows.
/-- The packed row `a` of the table: rows `0 .. 107` as computed, and the closed last row for every later `a`. -/
def tableRow (a : ℕ) : ℕ := if a ≤ 107 then rowAt a else finalRow

-- The upper bound that the table gives for one cell of one row.
/-- The upper bound of cell `n` in row `a`, as a real number. -/
def upperCell (a n : ℕ) : ℝ := (field (tableRow a) n : ℝ) / 10 ^ 10

-- The lower bound that the table gives for one cell of one row.
/-- The lower bound of cell `n` in row `a`, as a real number. -/
def lowerCell (a n : ℕ) : ℝ := -((field (tableRow a) (174 + n) : ℝ) / 10 ^ 10)

/-- The ratio of the step from row `a - 1` to row `a`, in units `10^-8`. -/
def stepRatio (a : ℕ) : ℕ := if a ≤ 107 then ratioAt a else 2125780

lemma table_row_shape (a : ℕ) : edgesOK (tableRow a) = true ∧ falls (tableRow a) = true := by
  unfold tableRow
  split_ifs with h
  · exact OneGridTable.row_ends a h
  · have hS := OneGridTable.last_row_facts.1
    simp only [OneGridTable.lastFacts, Bool.and_eq_true] at hS
    exact ⟨hS.1.1.1.1.2, hS.1.1.2⟩

-- The values of the two ends of every row of the table.
/-- The two ends of every row: the diagonal cell `0`, the tail cell `173` and the two small cells before it. -/
theorem row_edges (a : ℕ) : upperCell a 0 = 3 / 2 ∧ lowerCell a 0 = -1 ∧ upperCell a 173 = 1 / 10 ^ 6 ∧
    lowerCell a 173 = -(1 / 10 ^ 6) ∧
    ∀ m, m = 171 ∨ m = 172 → upperCell a m ≤ 3 / 10 ^ 6 ∧ -(3 / 10 ^ 6) ≤ lowerCell a m := by
  have h := (table_row_shape a).1
  simp only [edgesOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h174⟩, h173⟩, h347⟩, h171⟩, h172⟩, h345⟩, h346⟩ := h
  have small : ∀ x : ℕ, x ≤ 30000 → (x : ℝ) / 10 ^ 10 ≤ 3 / 10 ^ 6 := fun x hx => by
    have : (x : ℝ) ≤ 30000 := by exact_mod_cast hx
    linarith
  unfold upperCell lowerCell
  refine ⟨by rw [h0]; norm_num, by rw [h174]; norm_num [RowRule.boundUnit], by rw [h173]; norm_num,
    by rw [h347]; norm_num, ?_⟩
  rintro m (rfl | rfl)
  · exact ⟨small _ h171, neg_le_neg (small _ h345)⟩
  · exact ⟨small _ h172, neg_le_neg (small _ h346)⟩

/-- From row `95` on no field of a row is larger than the same field of the closed last row. -/
lemma table_row_le_last (a n : ℕ) (ha : 95 ≤ a) (hn : n < 348) : field (tableRow a) n ≤ field finalRow n := by
  unfold tableRow
  split_ifs with h
  · have := OneGridTable.last_row_facts.2 a ha h
    simp only [noLarger, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    exact this n hn
  · exact le_rfl

-- From row 95 on every cell lies inside the bounds of the closed last row.
/-- From row `95` on every cell lies inside the bounds of the closed last row. -/
theorem last_row_above (a n : ℕ) (ha : 95 ≤ a) (hn : n ≤ 173) :
    upperCell a n ≤ (field finalRow n : ℝ) / 10 ^ 10 ∧ -((field finalRow (174 + n) : ℝ) / 10 ^ 10) ≤ lowerCell a n := by
  have h1 := table_row_le_last a n ha (by omega)
  have h2 := table_row_le_last a (174 + n) ha (by omega)
  unfold upperCell lowerCell
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity),
    neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity))⟩

/-! ## The ratio of `ρ` from one row to the next -/

/-- `exp` of order 4 on `[0, 1]`, with its error term. -/
def expUpper (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96

/-- The exponent that the window bound gives for a step from a time at least `t_(95+j) = 20 q^j`. -/
def lateExponent (j : ℕ) : ℚ := (1 + 1 / 100000) * (10105628 / 10000000 / 50 + (20786 / 1000000 + 1 / 10000) / (20 * (51 / 50) ^ j))

/-- The exact checks of the ratios: the ratios of rows `96 .. 108` cover the window bound, no ratio is above
`.0455`, and the product of the 95 first factors is at most `12`. -/
def ratio_checks :
    (∀ j < 13, lateExponent j ≤ 1 ∧ expUpper (lateExponent j) ≤ 1 + (stepRatio (96 + j) : ℚ) / 10 ^ 8) ∧
    (∀ a < 109, stepRatio a ≤ 4550000) ∧ ∏ b ∈ range 95, (1 + (stepRatio (b + 1) : ℚ) / 10 ^ 8) ≤ 12 := by
  decide +kernel

lemma grid_time_late (j : ℕ) : gridTime (95 + j) = 20 * (51 / 50) ^ j := by
  unfold gridTime
  rw [pow_add, ← mul_assoc, mul_comm (20 : ℝ), mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 95 (by norm_num))]

set_option maxRecDepth 999 in
/-- The ratio bound for every step that ends at a row `a ≥ b`, from the check at row `b = 96 + j`. -/
lemma late_ratio (a j : ℕ) (ha : 96 + j ≤ a) (r : ℕ) (hX1 : lateExponent j ≤ 1)
    (hr : expUpper (lateExponent j) ≤ 1 + (r : ℚ) / 10 ^ 8) :
    primeProduct (rowLevel (a - 1)) ≤ (1 + (r : ℝ) / 10 ^ 8) * primeProduct (rowLevel a) := by
  have hT : 20 * (51 / 50 : ℝ) ^ j ≤ gridTime (a - 1) := by
    rw [← grid_time_late]; exact gridTime_mono (by omega)
  have h20 : 20 ≤ gridTime (a - 1) := gridTime_ge_twenty _ (by omega)
  have hstep : gridTime a = 51 / 50 * gridTime (a - 1) := gridTime_pred a (by omega)
  unfold rowLevel; rw [hstep]
  generalize gridTime (a - 1) = t at *
  have t0 : 0 < t := by linarith
  have hbig : (480000000 : ℝ) ≤ Real.exp t :=
    WayTwoMertensBridge.exp_twenty_ge.trans (Real.exp_le_exp.2 h20)
  have hx : (100000 : ℝ) ≤ Real.exp t := le_trans (by norm_num) hbig
  have main := WindowRatio.primeProduct_window_ratio _ _ hx (Real.exp_le_exp.2 (show t ≤ 51 / 50 * t by linarith))
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at main
  have hsmall := DiagonalCells.window_tail_small t h20
  have hfl : (100000 : ℝ) ≤ ⌊Real.exp t⌋₊ := by exact_mod_cast Nat.le_floor hx
  have hone : 1 + 1 / (⌊Real.exp t⌋₊ : ℝ) ≤ 1 + 1 / 100000 := by
    have := one_div_le_one_div_of_le (by norm_num) hfl
    linarith
  have hin : (10105628 / 10000000 * (51 / 50 * t - t) + 20786 / 1000000 + 1103 * (3 + 2 * t) / Real.exp t) / t ≤
      10105628 / 10000000 / 50 + (20786 / 1000000 + 1 / 10000) / (20 * (51 / 50) ^ j) := by
    have e : (10105628 / 10000000 * (51 / 50 * t - t) + 20786 / 1000000 + 1103 * (3 + 2 * t) / Real.exp t) / t =
        10105628 / 10000000 / 50 + (20786 / 1000000 + 1103 * (3 + 2 * t) / Real.exp t) / t := by field_simp; ring
    rw [e]
    gcongr
  have hE := mul_le_mul hone hin
    (div_nonneg (by have : 0 ≤ 1103 * (3 + 2 * t) / Real.exp t := by positivity
                    nlinarith) t0.le) (by positivity)
  have hX : ((lateExponent j : ℚ) : ℝ) =
      (1 + 1 / 100000) * (10105628 / 10000000 / 50 + (20786 / 1000000 + 1 / 10000) / (20 * (51 / 50) ^ j)) := by
    unfold lateExponent; push_cast; rfl
  rw [← hX] at hE
  have hX0 : 0 ≤ lateExponent j := by unfold lateExponent; positivity
  have htay : Real.exp (lateExponent j : ℝ) ≤ ((expUpper (lateExponent j) : ℚ) : ℝ) := by
    have h := Real.exp_bound' (x := (lateExponent j : ℝ)) (by exact_mod_cast hX0) (by exact_mod_cast hX1)
      (n := 4) (by norm_num)
    refine h.trans (le_of_eq ?_)
    simp only [expUpper, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hr' htay
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (primeProduct_pos _).le)
  exact (Real.exp_le_exp.2 hE).trans (htay.trans hr')

-- The prime product of one level is at most a stored factor times that of the next level.
/-- For every step `a ≥ 1`: `ρ(N_(a-1)) ≤ (1 + stepRatio a / 10^8) ρ(N_a)` with `N_a = ⌊exp (gridTime a)⌋`, and the
factor is at most `1.0455`. -/
theorem step_ratio_bound (a : ℕ) (ha : 1 ≤ a) :
    primeProduct (rowLevel (a - 1)) ≤ (1 + (stepRatio a : ℝ) / 10 ^ 8) * primeProduct (rowLevel a) ∧
      1 + (stepRatio a : ℝ) / 10 ^ 8 ≤ 1.0455 := by
  constructor
  · by_cases h : a ≤ 95
    · have e : stepRatio a = primeRatioSteps.getD (a - 1) 0 := by
        unfold stepRatio ratioAt; rw [if_pos (by omega : a ≤ 107), if_pos h]
      rw [e]; exact prime_ratio_all a ha h
    · have e : stepRatio a = stepRatio (96 + min (a - 96) 12) := by
        by_cases h' : a ≤ 107
        · congr 1; omega
        · unfold stepRatio; rw [if_neg h', if_neg (by omega)]
      obtain ⟨h1, h2⟩ := ratio_checks.1 (min (a - 96) 12) (by omega)
      rw [e]; exact late_ratio a _ (by omega) _ h1 h2
  · have : stepRatio a ≤ 4550000 := by
      by_cases h : a < 109
      · exact ratio_checks.2.1 a h
      · unfold stepRatio; rw [if_neg (by omega)]; norm_num
    rw [show (1.0455 : ℝ) = 1 + (4550000 : ℕ) / 10 ^ 8 by norm_num]
    gcongr

/-! ## The numbers of one cell -/

/-- The range of the sub-cells of every cell `1 .. 172`: it lies below the cell, it covers the window
`(q^(n-1) - 1, q^n - 1/q]`, and it holds the exact part when the window starts below `1/q` (`q = 51/50`). -/
def subcell_ranges : ∀ k < 172, RowRule.entryAt RowRule.lastSubCells (k + 1) < k + 1 ∧
    (RowRule.entryAt RowRule.firstSubCells (k + 1) = 0 ∨ (51 / 50 : ℚ) ^ (RowRule.entryAt RowRule.firstSubCells (k + 1) - 1) ≤ (51 / 50) ^ k - 1) ∧
    (51 / 50 : ℚ) ^ (k + 1) - 1 / (51 / 50) ≤ (51 / 50) ^ (RowRule.entryAt RowRule.lastSubCells (k + 1)) ∧
    ((51 / 50 : ℚ) ^ k - 1 < 1 / (51 / 50) → RowRule.isSmallCell (k + 1) = true) := by
  decide +kernel

/-- The upper step in natural numbers, read in real numbers; the lower step is its negative. -/
lemma real_step (r a W b : ℕ) (h : (RowRule.ratioUnit + r) * a + r * W ≤ RowRule.ratioUnit * b) :
    (1 + (r : ℝ) / 10 ^ 8) * ((a : ℝ) / 10 ^ 10 + (W : ℝ) / 10 ^ 10) - (W : ℝ) / 10 ^ 10 ≤ (b : ℝ) / 10 ^ 10 := by
  have h' : ((10 : ℝ) ^ 8 + r) * a + r * W ≤ 10 ^ 8 * b := by
    have := (Nat.cast_le (α := ℝ)).2 h
    unfold RowRule.ratioUnit at this
    push_cast at this
    linarith
  rw [← sub_nonneg]
  have e : (b : ℝ) / 10 ^ 10 - ((1 + (r : ℝ) / 10 ^ 8) * ((a : ℝ) / 10 ^ 10 + (W : ℝ) / 10 ^ 10) - (W : ℝ) / 10 ^ 10)
      = (10 ^ 8 * b - (((10 : ℝ) ^ 8 + r) * a + r * W)) / (10 ^ 8 * 10 ^ 10) := by
    field_simp; ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-- The cell rule for cell `k + 1` of every row `a ≥ 1`, in natural numbers: from row `108` on it follows from the
closed rule of the last row, because the row before is nowhere larger than the last row. -/
lemma row_rule (a k : ℕ) (ha : 1 ≤ a) (hk : k < 172) :
    (RowRule.ratioUnit + stepRatio a) * field (tableRow (a - 1)) (k + 2) + stepRatio a * widestLow (tableRow a) (k + 1) ≤
      RowRule.ratioUnit * field (tableRow a) (k + 1) ∧
    (field (tableRow a) (k + 175) = RowRule.boundUnit ∨ startAt a ≤ k + 1 ∧
      (RowRule.ratioUnit + stepRatio a) * field (tableRow (a - 1)) (k + 176) + stepRatio a * widest (tableRow a) 0 (k + 1) ≤
        RowRule.ratioUnit * field (tableRow a) (k + 175)) := by
  have read : ∀ m r s t, cellRule m r s t = true →
      (RowRule.ratioUnit + r) * field s (k + 2) + r * widestLow t (k + 1) ≤ RowRule.ratioUnit * field t (k + 1) ∧
      (field t (k + 175) = RowRule.boundUnit ∨ m ≤ k + 1 ∧
        (RowRule.ratioUnit + r) * field s (k + 176) + r * widest t 0 (k + 1) ≤ RowRule.ratioUnit * field t (k + 175)) := by
    intro m r s t h
    simp only [cellRule, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact h k hk
  by_cases h : a ≤ 107
  · have e : stepRatio a = ratioAt a := if_pos h
    rw [e, show tableRow a = rowAt a from if_pos h,
      show tableRow (a - 1) = rowAt (a - 1) from if_pos (by omega)]
    exact read _ _ _ _ (OneGridTable.cell_rule a ha h)
  · rw [show stepRatio a = 2125780 from if_neg h, show tableRow a = finalRow from if_neg h,
      show startAt a = 5 from if_neg (by omega)]
    have hS := OneGridTable.last_row_facts.1
    simp only [OneGridTable.lastFacts, Bool.and_eq_true] at hS
    obtain ⟨h1, h2⟩ := read _ _ _ _ hS.1.1.1.1.1
    have below : ∀ n < 348, field (tableRow (a - 1)) n ≤ field finalRow n := fun n hn =>
      table_row_le_last (a - 1) n (by omega) hn
    refine ⟨le_trans ?_ h1, h2.imp_right fun h => ⟨h.1, le_trans ?_ h.2⟩⟩
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (below _ (by omega))) _
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (below _ (by omega))) _

-- The numbers of one cell in the form that the cell step asks for.
/-- The numbers of cell `n` of row `a`, in the form that `cell_step` asks for: the sub-cells
`lo .. hi`, the bounds `W`, `W'` of their cells, and the step from cell `n + 1` of row `a - 1`. The lower bound is
`-1` or the cell lies in the window (`n ≥ startAt a`: `40` up to row `95`, `5` after it). -/
theorem cell_numbers (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hnN : n ≤ 172) :
    ∃ (lo hi : ℕ) (W W' : ℝ), hi < n ∧ 0 ≤ W ∧ 0 ≤ W' ∧
      (lo = 0 ∨ gridQ ^ (lo - 1) ≤ gridQ ^ (n - 1) - 1) ∧ gridQ ^ n - 1 / gridQ ≤ gridQ ^ hi ∧
      (gridQ ^ (n - 1) - 1 < 1 / gridQ → 1 ≤ W ∧ 0 ≤ W') ∧
      (∀ m, lo ≤ m → m ≤ hi → -W ≤ lowerCell a m ∧ upperCell a m ≤ W') ∧
      0 ≤ upperCell a n ∧
      (1 + (stepRatio a : ℝ) / 10 ^ 8) * (upperCell (a - 1) (n + 1) + W) - W ≤ upperCell a n ∧
      lowerCell a n ≤ 0 ∧
      (lowerCell a n = -1 ∨ startAt a ≤ n ∧
        lowerCell a n ≤ (1 + (stepRatio a : ℝ) / 10 ^ 8) * (lowerCell (a - 1) (n + 1) - W') + W') := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hU, hL⟩ := row_rule a k ha (by omega)
  obtain ⟨hhi, hlo, hhi2, hex⟩ := subcell_ranges k (by omega)
  set t := tableRow a with ht
  have le10 : ∀ x y : ℕ, x ≤ y → (x : ℝ) / 10 ^ 10 ≤ (y : ℝ) / 10 ^ 10 := fun x y h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have falling := (table_row_shape a).2
  rw [← ht] at falling
  simp only [falls, Nat.ble_eq, List.all_eq_true, List.mem_range, Bool.and_eq_true] at falling
  have window : ∀ m, RowRule.entryAt RowRule.firstSubCells (k + 1) ≤ m → m ≤ RowRule.entryAt RowRule.lastSubCells (k + 1) →
      field t m ≤ widest t 0 (k + 1) ∧ field t (174 + m) ≤ widest t 174 (k + 1) := by
    intro m h1 h2
    refine ⟨?_, OneGridTable.window_le t 174 (k + 1) m (fun i h1i hi => ?_) h1 h2 (by omega)⟩
    · have := OneGridTable.window_le t 0 (k + 1) m (fun i h1i hi => ?_) h1 h2 (by omega)
      · rwa [Nat.zero_add] at this
      · have := (falling (i - 1) (by omega)).1
        rwa [show i - 1 + 2 = 0 + i + 1 by omega, show i - 1 + 1 = 0 + i by omega] at this
    · have := (falling (i - 1) (by omega)).2
      rwa [show i - 1 + 176 = 174 + i + 1 by omega, show i - 1 + 175 = 174 + i by omega] at this
  refine ⟨RowRule.entryAt RowRule.firstSubCells (k + 1), RowRule.entryAt RowRule.lastSubCells (k + 1), (widestLow t (k + 1) : ℝ) / 10 ^ 10,
    (widest t 0 (k + 1) : ℝ) / 10 ^ 10, hhi, by positivity, by positivity,
    hlo.imp_right (fun h => ?_), ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]; have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 hhi2; push_cast at this; exact this
  · intro h
    rw [Nat.add_sub_cancel] at h
    replace hex := hex ((Rat.cast_lt (K := ℝ)).1 (by push_cast; exact h))
    refine ⟨?_, by positivity⟩
    have : RowRule.boundUnit ≤ widestLow t (k + 1) := by
      unfold widestLow; rw [hex, if_pos rfl]; exact le_max_right _ _
    refine le_trans ?_ (le10 _ _ this)
    norm_num [RowRule.boundUnit]
  · intro m h1 h2
    unfold lowerCell upperCell
    rw [← ht]
    exact ⟨neg_le_neg (le10 _ _ ((window m h1 h2).2.trans (le_max_left _ _))), le10 _ _ (window m h1 h2).1⟩
  · unfold lowerCell upperCell
    rw [← ht, show 174 + (k + 1) = k + 175 by omega, show 174 + (k + 1 + 1) = k + 176 by omega]
    refine ⟨by positivity, real_step _ _ _ _ hU, neg_nonpos.2 (by positivity), hL.imp ?_ ?_⟩
    · intro h; rw [h]; norm_num [RowRule.boundUnit]
    · refine fun h => ⟨h.1, ?_⟩
      have := real_step _ _ _ _ h.2
      linarith

/-! ## The diagonal cell -/

-- The excess on the diagonal cell of every later row is at most 3/2.
set_option maxRecDepth 999 in
/-- The diagonal cell of every row `a ≥ 1`: `D ≤ 3/2` for `N_(a-1) ≤ M ≤ N_a` and `y ≤ t_a`. Rows up to `95` from
the ratios of the rows before (`cell_zero_low`), later rows from the window bound (`diagonal_cells_bound`). -/
theorem diagonal_bound (a : ℕ) (ha : 1 ≤ a) (M y : ℝ) (hM1 : rowLevel (a - 1) ≤ M)
    (hM2 : M ≤ rowLevel a) (hy : y ≤ gridTime a) : excess M (Real.exp y) ≤ 3 / 2 := by
  by_cases h : a ≤ 95
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hM1
    set R : ℕ → ℝ := fun b => 1 + (stepRatio b : ℝ) / 10 ^ 8 with hR
    have one_le : ∀ b, 1 ≤ R b := fun b => le_add_of_nonneg_right (by positivity)
    have product : ∏ b ∈ range (k + 1), R (b + 1) ≤ 12 := by
      have all : ∏ b ∈ range 95, R (b + 1) ≤ 12 := by
        have := (Rat.cast_le (K := ℝ)).2 ratio_checks.2.2
        push_cast at this
        exact this
      refine le_trans ?_ all
      rw [← prod_range_mul_prod_Ico (fun b => R (b + 1)) h]
      have rest := prod_le_prod (s := Ico (k + 1) 95) (f := fun _ => (1 : ℝ)) (g := fun b => R (b + 1))
        (fun _ _ => zero_le_one) (fun b _ => one_le _)
      rw [prod_const_one] at rest
      exact le_mul_of_one_le_right (prod_nonneg fun b _ => zero_le_one.trans (one_le _)) rest
    refine DiagonalCells.cell_zero_low gridTime R (1658880 / 9699690) k ?_ ?_ (fun b => zero_lt_one.trans_le (one_le b))
      (fun b _ => (step_ratio_bound (b + 1) (by omega)).1) ?_ M y hM1 hM2 hy
    · rw [gridTime_pred (k + 1) (by omega), Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (by unfold gridQ; norm_num) (gridTime_pos k).le
    · have := FirstRow.rho_floor (rowLevel 0 : ℝ) (by exact_mod_cast floor_row_zero)
      rwa [Nat.floor_natCast] at this
    · have last : R (k + 1) ≤ 1.0455 := (step_ratio_bound (k + 1) (by omega)).2
      have := mul_le_mul (show R (k + 1) - 1 ≤ 0.0455 by norm_num at last ⊢; linarith) product
        (prod_nonneg fun b _ => zero_le_one.trans (one_le _)) (by norm_num)
      exact this.trans (by norm_num)
  · obtain ⟨j, rfl⟩ : ∃ j, a = 95 + (j + 1) := ⟨a - 96, by omega⟩
    have time : ∀ i, nodeTime (40 + i) = gridTime (95 + i) := fun i => by
      rw [grid_time_late, nodeTime, Nat.add_sub_cancel_left]; rfl
    refine DiagonalCells.diagonal_cells_bound (40 + (j + 1)) (by omega) M y ?_ ?_ (by rwa [time])
    · unfold nodeLevel
      rw [show 40 + (j + 1) - 1 = 40 + j by omega, time]
      exact hM1
    · unfold nodeLevel
      rw [time]; exact hM2

end
end OneGrid
end

section -- GridInduction
-- The induction over all rows of the one grid: every row has its cell bounds and its tail bound.

/-!
The induction over the rows of the one grid: for every row `a`, the tail bound `RowTail a` and the cell bounds
`CellBounds lowerCell upperCell a n` for all `n ≤ 173` (`grid_invariant`). Row 0 comes from `GridStart`; row `a` from
row `a - 1` with `cell_numbers`, `cell_step`, `row_tail_step` and `tail_cell_bounds`.
`last_row_shape` unpacks the facts of the closed last row `finalRow` that the tail bound (`LargeRatioTail`) needs.
-/

namespace OneGrid

set_option maxRecDepth 999 in
/-- The cells `0 .. 172` of row `a ≥ 1` from the cells `1 .. 173` of row `a - 1`. -/
lemma row_cells_step (a : ℕ) (ha : 1 ≤ a)
    (hprev : ∀ n, n ≤ 173 → CellBounds lowerCell upperCell (a - 1) n) :
    ∀ n, n ≤ 172 → CellBounds lowerCell upperCell a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · intro M y h1 h2 h3 h4
      have e1 : gridTime a * gridQ ^ 0 = gridTime a := by simp
      rw [e1] at h4
      exact ⟨by rw [(row_edges a).2.1]; exact FirstRow.excess_ge_neg_one _ _, by
        rw [(row_edges a).1]; exact diagonal_bound a ha M y h1 h2 h4⟩
    · obtain ⟨lo, hi, W, W', hhi, hW, hW', hlo, hhi2, hex, hcell, hU0, hU, hL0, hL⟩ :=
        cell_numbers a n ha hpos hn
      obtain ⟨hR, hR2⟩ := step_ratio_bound a ha
      have hcells : ∀ m, lo ≤ m → m ≤ hi → CellBounds lowerCell upperCell a m :=
        fun m _ h2 => ih m (by omega) (by omega)
      have hp := hprev (n + 1) (by omega)
      intro M y h1 h2 h3 h4
      have step := cell_step lowerCell upperCell a n lo hi ha hpos _ W W' hR hcells hcell hlo hhi2 hex hp
        M y h1 h2 h3 h4
      refine ⟨?_, step.1 hW hU0 hU⟩
      rcases hL with h | ⟨h5, h6⟩
      · rw [h]; exact FirstRow.excess_ge_neg_one _ _
      · refine step.2 (cell_window a n ?_) hW' hL0 h6
        unfold OneGridTable.startAt at h5
        split_ifs at h5 with h7
        · exact Or.inl ⟨gridTime_ge_three a, h5⟩
        · exact Or.inr ⟨gridTime_ge_twenty a (by omega), h5⟩

/-- Row `a ≥ 1` from row `a - 1`: the tail bound and all the cells `0 .. 173`. -/
lemma row_step (a : ℕ) (ha : 1 ≤ a) (hT : RowTail (a - 1))
    (hprev : ∀ n, n ≤ 173 → CellBounds lowerCell upperCell (a - 1) n) :
    RowTail a ∧ ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n := by
  have hle := row_cells_step a ha hprev
  obtain ⟨-, -, hu, hl, hm⟩ := row_edges a
  obtain ⟨hR, hR2⟩ := step_ratio_bound a ha
  have hT' : RowTail a := row_tail_step lowerCell upperCell a ha _ hR2 hR hT
    (fun m hm' => hle m (by omega)) (fun m hm' => (hm m hm').1) (fun m hm' => (hm m hm').2)
  refine ⟨hT', fun n hn => ?_⟩
  by_cases h : n ≤ 172
  · exact hle n h
  · obtain rfl : n = 173 := by omega
    exact tail_cell_bounds lowerCell upperCell a hT' hl.le (by rw [hu])

set_option maxRecDepth 999 in
/-- Row 0: the cells `0 .. 173` from the first row of Legendre's formula. -/
lemma row_zero_cells : ∀ n, n ≤ 173 → CellBounds lowerCell upperCell 0 n := by
  intro n hn
  obtain ⟨h0, h1, h2, h3, -⟩ := row_edges 0
  by_cases h : n = 0
  · subst h
    intro M y hM1 hM2 hy1 hy2
    rw [h0, h1]
    exact first_row_zero M y hM1 hM2 hy1 hy2
  · by_cases h' : n = 173
    · subst h'
      exact tail_cell_bounds lowerCell upperCell 0 first_row_tail_bound h3.le (by rw [h2])
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      intro M y hM1 hM2 hy1 hy2
      have := first_row_bounds k (by omega) M y hM1 hM2 hy1 hy2
      unfold lowerCell upperCell tableRow
      simpa [show 174 + (k + 1) = k + 175 by omega, add_comm] using this

-- Every row of the grid has its tail bound and all its cell bounds.
/-- **The grid invariant**: every row `a` has the tail bound and the cell bounds `lowerCell`, `upperCell` for `n ≤ 173`. -/
theorem grid_invariant : ∀ a, RowTail a ∧ ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n := by
  intro a
  induction a with
  | zero => exact ⟨first_row_tail_bound, row_zero_cells⟩
  | succ a ih => exact row_step (a + 1) (by omega) (by simpa using ih.1) (by simpa using ih.2)

-- The facts about the closed last row that the tail estimate needs.
/-- What the tail estimate needs of the last row `finalRow`, unpacked from `last_row_facts`: the fields fall from cell 1
on, `field 72 ≤ 10^9`, `field 173 = 10^4`, the lower fields are at most `3.64` times the upper ones from cell 72 on,
and the step integral is at most `.03486`. -/
theorem last_row_shape :
    (∀ j < 172, OneGridTable.field OneGridTable.finalRow (j + 2) ≤ OneGridTable.field OneGridTable.finalRow (j + 1)) ∧
      OneGridTable.field OneGridTable.finalRow 72 ≤ 10 ^ 9 ∧ OneGridTable.field OneGridTable.finalRow 173 = 10 ^ 4 ∧
      (∀ j < 102, 100 * OneGridTable.field OneGridTable.finalRow (246 + j) ≤
        364 * OneGridTable.field OneGridTable.finalRow (72 + j)) ∧
      OneGridTable.stepIntegral OneGridTable.finalRow ≤ 3486 / 100000 := by
  have h := OneGridTable.last_row_facts.1
  simp only [OneGridTable.lastFacts, OneGridTable.edgesOK, OneGridTable.cellRule, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hrule, ⟨⟨⟨⟨⟨⟨⟨-, -⟩, h173⟩, -⟩, -⟩, -⟩, -⟩, -⟩⟩, h72⟩, -⟩, h246⟩, hint⟩ := h
  refine ⟨fun j hj => ?_, h72, h173, h246, hint⟩
  have := (hrule j hj).1
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (le_trans (Nat.le_add_right _ _) this)) (by unfold RowRule.ratioUnit; norm_num)

end OneGrid
end

section -- WindowStepBudget
-- The one step function for the windows below 21/5 and what the last step needs about its sums.

/-!
The one step function `nearStep` for the upper windows below `21/5`, and what the closing step needs about `f`.

`nearStep` is the node table `lowRatioNodes` raised to `1105/10000`. It bounds the window below `2` (`mid_window`); on `[2, 21/5]` it is the constant
of `upper_window_bound`. `joinedStep ft` is `nearStep` up to `21/5` and the sieve tail `ft` after it; `joinedStep_sum_le` bounds its right-endpoint sums.
`TailBound` states what the tail must satisfy (proved in LargeRatioTail).
-/

namespace WindowBudget

/-- Values nonincreasing from `p`, tail constant `C` at most the last value. -/
def chainOK : List (ℚ × ℚ) → ℚ → ℚ → Bool
  | [], p, C => decide (C ≤ p)
  | (_, v) :: rest, p, C => decide (v ≤ p) && chainOK rest v C

/-- A step function that passes `chainOK` is antitone and stays between `C` and `p`. -/
theorem step_anti : ∀ (nodes : List (ℚ × ℚ)) (a p C : ℚ), chainOK nodes p C = true →
    ∀ x y : ℝ, x ≤ y → stepTailFrom nodes a C 0 y ≤ stepTailFrom nodes a C 0 x ∧
      stepTailFrom nodes a C 0 x ≤ p ∧ (C : ℝ) ≤ stepTailFrom nodes a C 0 y
  | [], a, p, C, h, x, y, _ => by
      simp only [chainOK, decide_eq_true_eq] at h
      simp only [stepTailFrom, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact ⟨le_rfl, by exact_mod_cast h, le_rfl⟩
  | (b, v) :: rest, a, p, C, h, x, y, hxy => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      have hvp : (v : ℝ) ≤ p := by exact_mod_cast h.1
      have ih := step_anti rest b v C h.2
      obtain ⟨_, hy1, hy2⟩ := ih y y le_rfl
      simp only [stepTailFrom]
      by_cases hx : x < (b : ℝ) <;> by_cases hy : y < (b : ℝ) <;> simp only [hx, hy, if_true, if_false]
      · exact ⟨le_rfl, hvp, hy2.trans hy1⟩
      · exact ⟨hy1, hvp, hy2⟩
      · exact absurd (hxy.trans_lt hy) hx
      · exact ⟨(ih x y hxy).1, (ih x y hxy).2.1.trans hvp, hy2⟩

/-- area of the step function `stepTailFrom nodes a C 0` on `[a, L]` (cap `L`, `a ≤ L`). -/
def areaC : List (ℚ × ℚ) → ℚ → ℚ → ℚ → ℚ
  | [], a, L, C => C * (L - a)
  | (b, v) :: rest, a, L, C => if L ≤ b then v * (L - a) else v * (b - a) + areaC rest b L C

def sortedOK : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, _) :: rest, a => decide (a ≤ b) && sortedOK rest b

theorem step_integral : ∀ (nodes : List (ℚ × ℚ)) (a p C L : ℚ), chainOK nodes p C = true →
    sortedOK nodes a = true → a ≤ L →
    ∫ x in (a : ℝ)..(L : ℝ), stepTailFrom nodes a C 0 x ≤ ((areaC nodes a L C : ℚ) : ℝ)
  | [], a, p, C, L, h, hs, haL => by
      have hc : ∀ x : ℝ, stepTailFrom [] a C 0 x = (C : ℝ) := fun x => by
        simp only [stepTailFrom, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      simp only [hc, intervalIntegral.integral_const, areaC, smul_eq_mul]
      push_cast
      apply le_of_eq; ring
  | (b, v) :: rest, a, p, C, L, h, hs, haL => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hv, hrest⟩ := h
      simp only [sortedOK, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hab, hsr⟩ := hs
      have hch : chainOK ((b, v) :: rest) v C = true := by
        simp [chainOK, hrest]
      have hanti : Antitone (stepTailFrom ((b, v) :: rest) a C 0) :=
        fun x y hxy => (step_anti ((b, v) :: rest) a v C hch x y hxy).1
      have hle : ∀ x, stepTailFrom ((b, v) :: rest) a C 0 x ≤ v := fun x =>
        (step_anti ((b, v) :: rest) a v C hch x x le_rfl).2.1
      have hint : ∀ u w : ℝ, IntervalIntegrable (stepTailFrom ((b, v) :: rest) a C 0) MeasureTheory.volume u w :=
        fun u w => hanti.intervalIntegrable
      have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
      by_cases hLb : L ≤ b
      · have h1 : ∫ x in (a : ℝ)..(L : ℝ), stepTailFrom ((b, v) :: rest) a C 0 x ≤ ∫ x in (a : ℝ)..(L : ℝ), (v : ℝ) :=
          intervalIntegral.integral_mono_on haL' (hint _ _) intervalIntegrable_const (fun x _ => hle x)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        simp only [areaC, if_pos hLb]
        push_cast
        nlinarith
      · push_neg at hLb
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        have hbL : (b : ℝ) ≤ L := by exact_mod_cast hLb.le
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b L)]
        have h1 : ∫ x in (a : ℝ)..(b : ℝ), stepTailFrom ((b, v) :: rest) a C 0 x ≤ ∫ x in (a : ℝ)..(b : ℝ), (v : ℝ) :=
          intervalIntegral.integral_mono_on hab' (hint _ _) intervalIntegrable_const (fun x _ => hle x)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have h2 : ∫ x in (b : ℝ)..(L : ℝ), stepTailFrom ((b, v) :: rest) a C 0 x =
            ∫ x in (b : ℝ)..(L : ℝ), stepTailFrom rest b C 0 x := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hbL] at hx
          simp only [stepTailFrom]
          rw [if_neg (not_lt.2 hx.1)]
        rw [h2]
        have h3 := step_integral rest b v C L hrest hsr hLb.le
        simp only [areaC, if_neg (not_le.2 hLb)]
        push_cast
        linarith

/-- Raising every node value to `m`, with tail `m`, gives a larger step function. -/
theorem step_raise (m : ℚ) (hm : 0 ≤ m) : ∀ (nodes : List (ℚ × ℚ)) (a : ℚ) (x : ℝ),
    stepTailFrom nodes a 0 0 x ≤ stepTailFrom (nodes.map fun n => (n.1, max n.2 m)) a m 0 x
  | [], a, x => by simpa [stepTailFrom] using hm
  | (b, v) :: rest, a, x => by
      simp only [List.map_cons, stepTailFrom]
      split_ifs
      exacts [by exact_mod_cast le_max_left v m, step_raise m hm rest b x]

def envNodes : List (ℚ × ℚ) := WindowStep.lowRatioNodes.map fun n => (n.1, max n.2 (1105 / 10000))

-- The one step function that bounds the upper windows below 21/5.
/-- The one step function of the windows below `21/5`. -/
noncomputable def nearStep : ℝ → ℝ := stepTail envNodes (1105 / 10000) 0

-- This step function falls, is at most 1 and is at least 1105/10000.
def nearStep_spec (x y : ℝ) (h : x ≤ y) : nearStep y ≤ nearStep x ∧ nearStep x ≤ 1 ∧ 1105 / 10000 ≤ nearStep y := by
  simpa [nearStep, stepTail] using step_anti envNodes 1 1 (1105 / 10000) (by decide +kernel) x y h

-- The upper window bound for ratios from 1 to 2.
/-- The upper window on `[1, 2)`, and its sharper form at `t = 20`. -/
def mid_window (r : ℝ) (h1 : 1 ≤ r) (h2 : r < 2) :
    (∀ t : ℝ, 20 ≤ t → excessExp (r * t) t ≤ nearStep r) ∧
    excessExp (r * 20) 20 ≤ nearStep r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  by_cases h : r < 361 / 200
  · have w := WindowStep.excess_le_step theta_lower_holds LibraryBridge.mertensProduct_lower theta_levels_hold 0 0 r h1 h
    have e : stepTail WindowStep.lowRatioNodes 0 0 r ≤ nearStep r := step_raise _ (by norm_num) _ _ _
    exact ⟨fun t ht => (w.1 t ht).trans e, w.2.trans (sub_le_sub_right e _)⟩
  · have w := WindowStep.far_check_ok theta_lower_holds LibraryBridge.mertensProduct_lower theta_levels_hold [(2, 1105 / 10000)] (361 / 200)
      (by decide +kernel) (by norm_num) (by norm_num [WindowStep.lastNode]) 0 0 r (by push_cast; linarith)
      (by simpa [WindowStep.lastNode] using h2)
    have e : stepTailFrom [(2, 1105 / 10000)] (361 / 200) 0 0 r ≤ nearStep r := by
      simpa [stepTailFrom, h2] using (nearStep_spec r r le_rfl).2.2
    exact ⟨fun t ht => (w.1 t ht).trans e, w.2.trans (sub_le_sub_right e _)⟩

def envB_int : ∫ x in (1 : ℝ)..(21 / 5), nearStep x ≤ 6110 / 10000 := by
  have h := step_integral envNodes 1 1 (1105 / 10000) (21 / 5) (by decide +kernel) (by decide +kernel) (by norm_num)
  have a : areaC envNodes 1 (21 / 5) (1105 / 10000) ≤ 6110 / 10000 := by decide +kernel
  replace a := (Rat.cast_le (K := ℝ)).2 a
  push_cast at h a
  exact h.trans a

-- The step function below 21/5 joined with a tail function above.
/-- `f` of `close_with_windows` for a sieve tail `ft`. -/
noncomputable def joinedStep (ft : ℝ → ℝ) (r : ℝ) : ℝ := if r ≤ 21 / 5 then nearStep r else ft r

-- The joined function falls when the tail function falls and starts low enough.
theorem joinedStep_anti (ft : ℝ → ℝ) (hA : AntitoneOn ft (Set.Ioi (21 / 5))) (hB : ∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) :
    Antitone (joinedStep ft) := by
  intro x y hxy
  unfold joinedStep
  split_ifs with hy hx hx
  · exact (nearStep_spec x y hxy).1
  · linarith
  · exact ((hB y (not_le.1 hy)).trans (by norm_num)).trans (nearStep_spec x x le_rfl).2.2
  · exact hA (not_le.1 hx) (not_le.1 hy) hxy

-- The joined function is never negative.
theorem joinedStep_nonneg (ft : ℝ → ℝ) (h0 : ∀ r, 21 / 5 < r → 0 ≤ ft r) (r : ℝ) : 0 ≤ joinedStep ft r := by
  unfold joinedStep
  split_ifs with h
  · exact le_trans (by norm_num) (nearStep_spec r r le_rfl).2.2
  · exact h0 r (not_le.1 h)

-- Right endpoint sums of the joined function are bounded by a constant plus the tail integral.
/-- Right-endpoint sums of `joinedStep ft` are at most `6110/10000` plus the integral of the tail. -/
theorem joinedStep_sum_le (ft : ℝ → ℝ) (hA : AntitoneOn ft (Set.Ioi (21 / 5))) (h0 : ∀ r, 21 / 5 < r → 0 ≤ ft r)
    (hB : ∀ r, 21 / 5 < r → ft r ≤ 104 / 1000)
    (hint : MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5))) (Itail : ℝ)
    (hI : ∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ Itail)
    (N : ℕ) (r : ℕ → ℝ) (hr : Monotone r) (hr0 : r 0 = 1) :
    ∑ j ∈ Finset.range N, (r (j + 1) - r j) * joinedStep ft (r (j + 1)) ≤ 6110 / 10000 + Itail := by
  have hAn := joinedStep_anti ft hA hB
  have h1 : ∀ u w, IntervalIntegrable (joinedStep ft) MeasureTheory.volume u w := fun _ _ => hAn.intervalIntegrable
  have h0' : ∀ᵐ x, 0 ≤ joinedStep ft x := Filter.Eventually.of_forall (joinedStep_nonneg ft h0)
  have e : Set.EqOn (joinedStep ft) ft (Set.Ioi (21 / 5)) := fun x hx => if_neg (not_le.2 hx)
  have hs : ∑ j ∈ Finset.range N, (r (j + 1) - r j) * joinedStep ft (r (j + 1)) ≤ ∫ x in (r 0)..(r N), joinedStep ft x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals fun k _ => h1 _ _]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa using intervalIntegral.integral_mono_on (hr j.le_succ) intervalIntegrable_const (h1 _ _)
      fun x hx => hAn hx.2
  rw [hr0] at hs
  have hm : (21 / 5 : ℝ) ≤ max (r N) (21 / 5) := le_max_right _ _
  have h2 : ∫ x in (1 : ℝ)..(r N), joinedStep ft x ≤ ∫ x in (1 : ℝ)..(max (r N) (21 / 5)), joinedStep ft x :=
    intervalIntegral.integral_mono_interval le_rfl (hr0 ▸ hr N.zero_le) (le_max_left _ _)
      (MeasureTheory.ae_restrict_of_ae h0') (h1 _ _)
  have h3 : ∫ x in (1 : ℝ)..(21 / 5), joinedStep ft x ≤ 6110 / 10000 := by
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans_le envB_int
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact if_pos hx.2
  have h4 : ∫ x in (21 / 5 : ℝ)..(max (r N) (21 / 5)), joinedStep ft x ≤ Itail := by
    rw [intervalIntegral.integral_of_le hm]
    refine (MeasureTheory.setIntegral_mono_set (hint.congr_fun e.symm measurableSet_Ioi)
      (MeasureTheory.ae_restrict_of_ae h0') (Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Ioi_self hx)).trans ?_
    rwa [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1 1 (21 / 5)) (h1 _ (max (r N) (21 / 5)))] at h2
  linarith

-- Says that a function bounds the excess for all ratios above 21/5.
/-- The sieve for `r > 21/5` (and its lower window), at the level `ft`; proved in LargeRatioTail. -/
def TailBound (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 21 / 5 < r → D (r * t) t ≤ ft r) ∧
  (∀ r : ℝ, 21 / 5 < r → D (r * 20) 20 ≤ ft r - 3 / 100 * Real.exp (-(20 * (r - 1)))) ∧
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 21 / 5 < r → -(91 / 25 : ℝ) * ft r ≤ D (r * t + Real.log 4) t)

end WindowBudget
end

section -- LargeRatioTail
-- The bound of the excess for ratios above 21/5, taken from all rows of the one grid.

/-!
# The sieve tail above `r = 21/5`, from the one grid
`htail_bundle_inv` proves the parts of `WindowBudget.TailBound excessExp gft`, with antitonicity, bounds and the integral
`≤ 385/10000` of `gft`, from the cell bounds and the tail bound of all rows `a ≥ 96` (`OneGrid.grid_invariant`).
`large_ratio_tail` is the premise-free form. Pitfall: a binder of type `gridQ ^ 172 < _` breaks a linter (max recursion);
use `≤`, or `c = gridQ ^ 172`.
-/

open Finset MeasureTheory Set OneGrid OneGridTable

/-! ## the envelope -/

noncomputable section

/-- The envelope value of cell `n`: the closed last row of the table, in real numbers. -/
def Vr (n : ℕ) : ℝ := (field finalRow n : ℝ) / 10 ^ 10

lemma tele (f : ℕ → ℝ) (a : ℕ) : ∀ b, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring


/-- the exponential tail of the envelope (beyond the table and the `1e-6` floor): `1/2200 e^{-(r-21/5)/8}`. -/
def gTail (r : ℝ) : ℝ := (1 / 2200) * Real.exp (-((r - 21 / 5) / 8))

/-- the step weights `d_j = V_j - V_{j+1} ≥ 0`. -/
def gd (j : ℕ) : ℝ := Vr j - Vr (j + 1)

lemma gd_nonneg (j : ℕ) (hj : j ∈ Finset.Ico 72 173) : 0 ≤ gd j := by
  have hj' := Finset.mem_Ico.1 hj
  have h := last_row_shape.1 (j - 1) (by omega)
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h
  have : (field finalRow (j + 1) : ℝ) ≤ field finalRow j := by exact_mod_cast h
  unfold gd Vr
  exact sub_nonneg.2 (div_le_div_of_nonneg_right this (by positivity))

/-- THE ENVELOPE (antitone step function + exponential tail). -/
def gft (r : ℝ) : ℝ := gTail r + ∑ j ∈ Finset.Ico 72 173, gd j * (if r ≤ gridQ ^ (j + 1) then 1 else 0)

lemma gTail_pos (r : ℝ) : 0 < gTail r := by unfold gTail; positivity

lemma gTail_anti : Antitone gTail := by
  intro a b hab
  unfold gTail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  linarith

lemma gft_anti : Antitone gft := by
  intro a b hab
  unfold gft
  apply add_le_add (gTail_anti hab)
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (gd_nonneg j hj)
  by_cases hb : b ≤ gridQ ^ (j + 1)
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]; split_ifs <;> norm_num

lemma gft_sum_nonneg (r : ℝ) : 0 ≤ ∑ j ∈ Finset.Ico 72 173, gd j * (if r ≤ gridQ ^ (j + 1) then 1 else 0) := by
  apply Finset.sum_nonneg
  intro j hj
  apply mul_nonneg (gd_nonneg j hj)
  split_ifs <;> norm_num

lemma gft_nonneg (r : ℝ) : 0 ≤ gft r := add_nonneg (gTail_pos r).le (gft_sum_nonneg r)

lemma VrNC : Vr 173 = 1 / 10 ^ 6 := by
  unfold Vr; rw [last_row_shape.2.2.1]; norm_num

lemma gd_sum (a : ℕ) (ha : a ≤ 173) : ∑ j ∈ Finset.Ico a 173, gd j = Vr a - Vr 173 := by
  unfold gd; exact tele Vr a 173 ha

/-- upper bound of the envelope. -/
lemma gft_le (r : ℝ) : gft r ≤ gTail r + (Vr 72 - Vr 173) := by
  unfold gft
  refine add_le_add (le_refl _) ?_
  rw [← gd_sum 72 (by omega)]
  apply Finset.sum_le_sum
  intro j hj
  have := gd_nonneg j hj
  split_ifs <;> nlinarith

/-- lower bound of the envelope: `V_n - V_{NC+1} + tail` as soon as `r ≤ q^{n+1}`. -/
lemma gft_ge (r : ℝ) (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ 173) (hr : r ≤ gridQ ^ (n + 1)) :
    gTail r + (Vr n - Vr 173) ≤ gft r := by
  unfold gft
  refine add_le_add (le_refl _) ?_
  rw [← gd_sum n hn2]
  calc ∑ j ∈ Finset.Ico n 173, gd j
      = ∑ j ∈ Finset.Ico n 173, gd j * (if r ≤ gridQ ^ (j + 1) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_Ico.1 hj
        have : gridQ ^ (n + 1) ≤ gridQ ^ (j + 1) := pow_le_pow_right₀ gridQ_gt_one.le (by omega)
        rw [if_pos (hr.trans this)]; ring
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Ico_subset_Ico hn1 le_rfl
        · intro j hj _
          apply mul_nonneg (gd_nonneg j hj)
          split_ifs <;> norm_num

/-! ## sharpened integral -/

lemma gTail_eq (r : ℝ) : gTail r = (Real.exp (21 / 40) / 2200) * Real.exp ((-1 / 8 : ℝ) * r) := by
  unfold gTail
  have : -((r - 21 / 5) / 8) = (21 / 40 : ℝ) + (-1 / 8 : ℝ) * r := by ring
  rw [this, Real.exp_add]; ring

lemma gTail_int : IntegrableOn gTail (Set.Ioi (21 / 5)) ∧ ∫ r in Set.Ioi (21 / 5 : ℝ), gTail r = 4 / 1100 := by
  have hfun : gTail = fun r => (Real.exp (21 / 40) / 2200) * Real.exp ((-1 / 8 : ℝ) * r) := funext gTail_eq
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_Ioi (by norm_num) _).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  have : Real.exp ((-1 / 8 : ℝ) * (21 / 5)) = (Real.exp (21 / 40))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; norm_num
  rw [this]
  have hp := Real.exp_pos (21 / 40 : ℝ)
  field_simp
  norm_num

lemma step_int (b : ℝ) (hb : 21 / 5 ≤ b) (c : ℝ) :
    IntegrableOn (fun r : ℝ => c * (if r ≤ b then (1 : ℝ) else 0)) (Set.Ioi (21 / 5)) ∧
    ∫ r in Set.Ioi (21 / 5 : ℝ), c * (if r ≤ b then (1 : ℝ) else 0) = c * (b - 21 / 5) := by
  have hf : (fun r : ℝ => c * (if r ≤ b then (1 : ℝ) else 0)) = (Set.Iic b).indicator (fun _ => c) := by
    funext r
    by_cases h : r ≤ b <;> simp [Set.indicator, h]
  rw [hf]
  have hi : Set.Ioi (21 / 5 : ℝ) ∩ Set.Iic b = Set.Ioc (21 / 5) b := by
    ext x; simp [Set.mem_Ioc, and_comm]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.IntegrableOn, MeasureTheory.integrable_indicator_iff measurableSet_Iic,
      MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hi]
    exact integrableOn_const (s := Set.Ioc (21 / 5) b) (by simp)
  · rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, hi]
    simp [Real.volume_real_Ioc, hb, mul_comm]

lemma gq_pow_ge (j : ℕ) (hj : 72 ≤ j) : (21 / 5 : ℝ) ≤ gridQ ^ (j + 1) := by
  have h73 : (21 / 5 : ℝ) ≤ gridQ ^ 73 := by unfold gridQ; norm_num
  exact h73.trans (pow_le_pow_right₀ gridQ_gt_one.le (by omega))

lemma Iq_cast : (stepIntegral finalRow : ℝ) = ∑ j ∈ Finset.Ico 72 173, gd j * (gridQ ^ (j + 1) - 21 / 5) := by
  unfold stepIntegral gd Vr gridQ
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- (a) the SHARPENED integral bound: `∫_{r>21/5} gft ≤ .0385` (step integral `≤ .03486` + tail `.0037`). -/
theorem gft_integral : IntegrableOn gft (Set.Ioi (21 / 5)) ∧ ∫ r in Set.Ioi (21 / 5 : ℝ), gft r ≤ 385 / 10000 := by
  obtain ⟨hT1, hT2⟩ := gTail_int
  have hs : ∀ j ∈ Finset.Ico 72 173,
      IntegrableOn (fun r : ℝ => gd j * (if r ≤ gridQ ^ (j + 1) then (1 : ℝ) else 0)) (Set.Ioi (21 / 5)) := by
    intro j hj
    exact (step_int _ (gq_pow_ge j (Finset.mem_Ico.1 hj).1) (gd j)).1
  have hfun : gft = fun r => gTail r + ∑ j ∈ Finset.Ico 72 173, gd j * (if r ≤ gridQ ^ (j + 1) then (1 : ℝ) else 0) := rfl
  have hsum : IntegrableOn (fun r : ℝ => ∑ j ∈ Finset.Ico 72 173, gd j * (if r ≤ gridQ ^ (j + 1) then (1 : ℝ) else 0))
      (Set.Ioi (21 / 5)) := integrable_finsetSum _ hs
  refine ⟨by rw [hfun]; exact hT1.add hsum, ?_⟩
  rw [hfun]
  rw [integral_add hT1 hsum, hT2, integral_finsetSum _ hs]
  have h1 : ∑ j ∈ Finset.Ico 72 173, ∫ r in Set.Ioi (21 / 5 : ℝ), gd j * (if r ≤ gridQ ^ (j + 1) then (1 : ℝ) else 0)
      = (stepIntegral finalRow : ℝ) := by
    rw [Iq_cast]
    apply Finset.sum_congr rfl
    intro j hj
    exact (step_int _ (gq_pow_ge j (Finset.mem_Ico.1 hj).1) (gd j)).2
  rw [h1]
  have h2 : (stepIntegral finalRow : ℝ) ≤ 3486 / 100000 := by
    have := (Rat.cast_le (K := ℝ)).2 last_row_shape.2.2.2.2
    push_cast at this
    exact this
  linarith

/-! ## floor lemma, level lookup, numerics -/

theorem H_floor (T x : ℝ) (hT : 0 ≤ T) : roughSum T x = roughSum (⌊T⌋₊ : ℝ) x := by
  have h : rough T = rough (⌊T⌋₊ : ℝ) := by
    funext m
    apply propext
    unfold rough
    constructor
    · intro h p hp hpm
      have := h p hp hpm
      exact_mod_cast (Nat.floor_lt hT).2 this
    · intro h p hp hpm
      have := h p hp hpm
      exact (Nat.floor_lt hT).1 (by exact_mod_cast this)
  unfold roughSum
  rw [h]

theorem Dg_floor (T x : ℝ) (hT : 0 ≤ T) : excess T x = excess (⌊T⌋₊ : ℝ) x := by
  unfold excess
  rw [H_floor T x hT, Nat.floor_natCast]

set_option maxRecDepth 999 in
/-- for `t ≥ 20` there is a row `a ≥ 96` with `t_(a-1) ≤ t ≤ t_a`. -/
lemma exists_level (t : ℝ) (ht : 20 ≤ t) : ∃ a : ℕ, 96 ≤ a ∧ gridTime (a - 1) ≤ t ∧ t ≤ gridTime a := by
  have h95 : gridTime 95 = 20 := by unfold gridTime; field_simp
  have hex : ∃ m : ℕ, t ≤ gridTime (96 + m) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / 20) gridQ_gt_one
    have h : ∀ k, gridTime (95 + k) = 20 * gridQ ^ k := fun k => by
      unfold gridTime gridQ; rw [pow_add]; field_simp
    refine ⟨m, le_trans ?_ (gridTime_mono (show 95 + m ≤ 96 + m by omega))⟩
    rw [h]
    linarith [(div_lt_iff₀ (by norm_num : (0:ℝ) < 20)).1 hm]
  refine ⟨96 + Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · rw [h, show 96 + 0 - 1 = 95 from rfl, h95]; exact ht
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show 96 + Nat.find hex - 1 = 96 + (Nat.find hex - 1) by omega]
    exact (not_le.1 this).le

-- NOTE: no hypothesis of the form `gridQ ^ (big literal) < _` may be introduced as a binder (linter constructorNameAsVariable
-- fails with max recursion); the numerics are stated with an abstract `x ≤ gridQ ^ n` instead.
theorem lt71 (n : ℕ) (hn : n ≤ 71) (x : ℝ) (hx : x ≤ gridQ ^ n) : x < 21 / 5 / gridQ :=
  lt_of_le_of_lt (hx.trans (pow_le_pow_right₀ gridQ_gt_one.le hn)) (by unfold gridQ; norm_num)

theorem le174 (n : ℕ) (hn : n ≤ 174) (x : ℝ) (hx : x ≤ gridQ ^ n) : x ≤ 32 :=
  (hx.trans (pow_le_pow_right₀ gridQ_gt_one.le hn)).trans (by unfold gridQ; norm_num)

theorem le172 (x : ℝ) (hx : x = gridQ ^ 172) : x ≤ 35 :=
  hx.le.trans (by unfold gridQ; norm_num)

lemma r_le_32 (n : ℕ) (hn : n ≤ 173) (r : ℝ) (hr : r ≤ gridQ ^ (n + 1)) : r ≤ 32 :=
  le174 (n + 1) (by omega) r hr

lemma c_le_pow (c : ℝ) (hc : c = gridQ ^ 172) (k : ℕ) (hk : 173 ≤ k) : c * gridQ ≤ gridQ ^ k := by
  rw [hc, ← pow_succ]; exact pow_le_pow_right₀ gridQ_gt_one.le hk

lemma c_le_pow' (c : ℝ) (hc : c = gridQ ^ 172) (k : ℕ) (hk : 173 ≤ k) : c ≤ gridQ ^ k := by
  rw [hc]; exact pow_le_pow_right₀ gridQ_gt_one.le (by omega)

set_option maxRecDepth 999 in
lemma tail_pack (hTl : ∀ a, 96 ≤ a → RowTail a) (a : ℕ) (ha : 96 ≤ a) (M y c : ℝ) (hc : c = gridQ ^ 172)
    (h1 : (⌊Real.exp (gridTime (a - 1))⌋₊ : ℝ) ≤ M) (h2 : M ≤ (⌊Real.exp (gridTime a)⌋₊ : ℝ)) (hy : gridTime a * c < y) :
    |excess M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gridTime a - c)) := by
  have key := hTl a ha M y h1 h2 (by rw [← hc]; exact hy)
  rw [hc]; exact key

set_option maxRecDepth 999 in
/-- the cell lookup (b): for `t ≥ 20`, `z = r t + s` (`0 ≤ s ≤ 3/2`), `r > 21/5`: either a table cell `72 ≤ n ≤ 173`
with `r ≤ q^(n+1)` (and the bounds of cell `n` of some row `a`), or a tail height `w = z/t_a > q^173` with the tail bound. -/
lemma cell_core (hinv : ∀ a, 96 ≤ a → ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n)
    (hTl : ∀ a, 96 ≤ a → RowTail a)
    (t s r : ℝ) (ht : 20 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 2) (hr : 21 / 5 < r) :
    (∃ a n : ℕ, 96 ≤ a ∧ 72 ≤ n ∧ n ≤ 173 ∧ r ≤ gridQ ^ (n + 1) ∧
        lowerCell a n ≤ excess (Real.exp t) (Real.exp (r * t + s)) ∧ excess (Real.exp t) (Real.exp (r * t + s)) ≤ upperCell a n) ∨
    (∃ w c : ℝ, c = gridQ ^ 172 ∧ c * gridQ < w ∧ r / gridQ ≤ w ∧ w ≤ r + 3 / 40 ∧
        |excess (Real.exp t) (Real.exp (r * t + s))| ≤ 1 / 10 ^ 6 * Real.exp (-(w - c))) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_level t ht
  have hτ := gridTime_pos i
  have hτ20 := gridTime_ge_twenty i (by omega)
  have hgq := gridQ_pos
  have hgq1 := gridQ_gt_one
  have hτq : gridTime i ≤ gridQ * t := (gridTime_pred i (by omega)).le.trans (mul_le_mul_of_nonneg_left h1 hgq.le)
  set τ := gridTime i with hτdef
  set y := r * t + s with hy
  have hr0 : 0 < r := by linarith
  have hw1 : r / gridQ ≤ y / τ := by
    rw [div_le_div_iff₀ hgq hτ]
    nlinarith
  have hw2 : y / τ ≤ r + 3 / 40 := by
    rw [div_le_iff₀ hτ]
    nlinarith
  have hex : ∃ m : ℕ, y / τ ≤ gridQ ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (y / τ) gridQ_gt_one
    exact ⟨m, hm.le⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ y / τ ≤ gridQ ^ k := fun k hk => Nat.find_min hex hk
  set n := Nat.find hex with hn
  have hrg : (21 / 5 : ℝ) / gridQ < r / gridQ := div_lt_div_of_pos_right hr hgq
  have hn72 : 72 ≤ n := by
    by_contra hlt
    push Not at hlt
    have := lt71 n (by omega) (y / τ) hspec
    linarith
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcell1 : gridQ ^ k < y / τ := by
    have := hmin k (by omega)
    push Not at this
    exact this
  have hcell2 : y / τ ≤ gridQ ^ (k + 1) := by rw [← hk]; exact hspec
  have hM := (Real.exp_pos t).le
  have hD := Dg_floor (Real.exp t) (Real.exp y) hM
  have hM1 : (⌊Real.exp (gridTime (i - 1))⌋₊ : ℝ) ≤ (⌊Real.exp t⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono (Real.exp_le_exp.2 h1)
  have hM2 : (⌊Real.exp t⌋₊ : ℝ) ≤ (⌊Real.exp (gridTime i)⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono (Real.exp_le_exp.2 h2)
  by_cases hnN : n ≤ 173
  · left
    refine ⟨i, n, hi, hn72, hnN, ?_, ?_⟩
    · have : r / gridQ ≤ gridQ ^ n := hw1.trans hspec
      rw [div_le_iff₀ hgq] at this
      calc r ≤ gridQ ^ n * gridQ := this
        _ = gridQ ^ (n + 1) := by rw [pow_succ]
    · have hc := hinv i hi n hnN (⌊Real.exp t⌋₊ : ℝ) y hM1 hM2 (by
          rw [hk, pow_succ]
          have e : τ * (gridQ ^ k * gridQ) / gridQ = τ * gridQ ^ k := by field_simp
          rw [e]
          have := (lt_div_iff₀ hτ).1 hcell1
          linarith) (by
          have := (div_le_iff₀ hτ).1 (hspec)
          linarith)
      rw [hD]; exact hc
  · right
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gridQ ^ 172 := ⟨_, rfl⟩
    have hNk : 173 ≤ k := by omega
    have hck := c_le_pow c hc k hNk
    have hck' := c_le_pow' c hc k hNk
    refine ⟨y / τ, c, hc, by linarith, hw1, hw2, ?_⟩
    have hyy : τ * c < y := by
      have := (lt_div_iff₀ hτ).1 (show c < y / τ by linarith)
      linarith
    rw [hD]
    exact tail_pack hTl i hi _ y c hc hM1 hM2 hyy

lemma exp4_le : Real.exp 4 ≤ 100 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := (Real.exp_pos 1).le
  rw [h]
  calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1.le 4
    _ ≤ 100 := by norm_num

lemma gTail_lb (r : ℝ) (hr : r ≤ 32) : 1 / 10 ^ 5 ≤ gTail r := by
  unfold gTail
  have h1 : Real.exp (-(7 / 2)) ≤ Real.exp (-((r - 21 / 5) / 8)) := Real.exp_le_exp.2 (by linarith)
  have h2 : (1 : ℝ) / 40 ≤ Real.exp (-(7 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h7 : Real.exp (7 / 2) ^ 2 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h8 : Real.exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7
    have h9 : Real.exp (7 / 2) ^ 2 ≤ 40 ^ 2 := by rw [h7]; refine h8.trans ?_; norm_num
    simpa using le_of_sq_le_sq h9 (by norm_num)
  nlinarith

lemma gTail_le_milli (r : ℝ) (hr : 21 / 5 < r) : gTail r ≤ 1 / 1000 := by
  unfold gTail
  have : Real.exp (-((r - 21 / 5) / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

lemma gTail_margin (r : ℝ) (hr : 21 / 5 < r) :
    3 / 100 * Real.exp (-(20 * (r - 1))) ≤ gTail r / 2 := by
  unfold gTail
  have e : Real.exp (-(20 * (r - 1))) =
      Real.exp (-((r - 21 / 5) / 8)) * Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h63 : Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) ≤ 1 / 132 := by
    have h1 : Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) ≤ Real.exp (-63) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : (132 : ℝ) ≤ Real.exp 63 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 63) (by norm_num); linarith
    have h3 : Real.exp (-63) ≤ 1 / 132 := by
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 63) (by norm_num)]
      simpa using h2
    exact h1.trans h3
  rw [e]
  have hp := Real.exp_pos (-((r - 21 / 5) / 8))
  nlinarith

/-- case B (tail height): `|D| ≤ gTail r / 2`. -/
lemma tail_small (r w c d : ℝ) (hr : 21 / 5 < r) (hc : c ≤ 35) (hw : c * gridQ < w) (hrw : r / gridQ ≤ w)
    (hd : |d| ≤ 1 / 10 ^ 6 * Real.exp (-(w - c))) : |d| ≤ gTail r / 2 := by
  refine hd.trans ?_
  unfold gTail
  have hq : gridQ = 51 / 50 := rfl
  rw [hq] at hw hrw
  have hrw' : r ≤ w * (51 / 50) := by
    rw [div_le_iff₀ (by norm_num)] at hrw; exact hrw
  have e : Real.exp (-(w - c)) =
      Real.exp (-((r - 21 / 5) / 8)) * Real.exp (-(w - c) + (r - 21 / 5) / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(w - c) + (r - 21 / 5) / 8) ≤ Real.exp 4 := Real.exp_le_exp.2 (by nlinarith)
  have h5 := exp4_le
  have hp := Real.exp_pos (-((r - 21 / 5) / 8))
  have h6 : Real.exp (-(w - c) + (r - 21 / 5) / 8) ≤ 100 := h4.trans h5
  rw [e]
  nlinarith

lemma gft_ge_tail (r : ℝ) : gTail r ≤ gft r := by
  unfold gft
  have := gft_sum_nonneg r
  linarith

/-- case A: the table value is below the envelope, with `gTail/2` to spare. -/
lemma caseA_up (r : ℝ) (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ 173) (hr : r ≤ gridQ ^ (n + 1)) :
    Vr n + gTail r / 2 ≤ gft r := by
  have h1 := gft_ge r n hn1 hn2 hr
  have h2 := gTail_lb r (r_le_32 n hn2 r hr)
  rw [VrNC] at h1
  linarith

lemma low_le_Vr (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ 173) : (field finalRow (174 + n) : ℝ) / 10 ^ 10 ≤ 91 / 25 * Vr n := by
  have h := last_row_shape.2.2.2.1 (n - 72) (by omega)
  rw [show 246 + (n - 72) = 174 + n by omega, show 72 + (n - 72) = n by omega] at h
  have h' : (100 : ℝ) * field finalRow (174 + n) ≤ 364 * field finalRow n := by exact_mod_cast h
  unfold Vr
  linarith

theorem up_conj (hinv : ∀ a, 96 ≤ a → ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n)
    (hTl : ∀ a, 96 ≤ a → RowTail a) (t : ℝ) (ht : 20 ≤ t) (r : ℝ) (hr : 21 / 5 < r) :
    excess (Real.exp t) (Real.exp (r * t)) ≤ gft r - gTail r / 2 := by
  have hc := cell_core hinv hTl t 0 r ht le_rfl (by norm_num) hr
  rw [add_zero] at hc
  rcases hc with ⟨a, n, ha, h1, h2, h3, _, h5⟩ | ⟨w, c, hc, hw, hrw, _, hd⟩
  · have := caseA_up r n h1 h2 h3
    have : upperCell a n ≤ Vr n := (last_row_above a n (by omega) h2).1
    linarith
  · have := tail_small r w c _ hr (le172 c hc) hw hrw hd
    have h1 := le_abs_self (excess (Real.exp t) (Real.exp (r * t)))
    have := gft_ge_tail r
    linarith

theorem low_conj (hinv : ∀ a, 96 ≤ a → ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n)
    (hTl : ∀ a, 96 ≤ a → RowTail a) (t : ℝ) (ht : 20 ≤ t) (r : ℝ) (hr : 21 / 5 < r) :
    -(91 / 25 : ℝ) * gft r ≤ excess (Real.exp t) (Real.exp (r * t + Real.log 4)) := by
  have hl4 : Real.log 4 < 1.3863 := log_four_below
  have hl0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc := cell_core hinv hTl t (Real.log 4) r ht hl0.le (by linarith) hr
  rcases hc with ⟨a, n, ha, h1, h2, h3, h4, _⟩ | ⟨w, c, hc, hw, hrw, _, hd⟩
  · have := caseA_up r n h1 h2 h3
    have : -((field finalRow (174 + n) : ℝ) / 10 ^ 10) ≤ lowerCell a n := (last_row_above a n (by omega) h2).2
    have := low_le_Vr n h1 h2
    have := gTail_pos r
    linarith
  · have := tail_small r w c _ hr (le172 c hc) hw hrw hd
    have h1 := neg_abs_le (excess (Real.exp t) (Real.exp (r * t + Real.log 4)))
    have := gft_ge_tail r
    have := gTail_pos r
    linarith

theorem htail_bundle_inv (hinv : ∀ a, 96 ≤ a → ∀ n, n ≤ 173 → CellBounds lowerCell upperCell a n)
    (hTl : ∀ a, 96 ≤ a → RowTail a) :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 385 / 10000) ∧ WindowBudget.TailBound excessExp ft := by
  refine ⟨gft, gft_anti.antitoneOn _, fun r _ => gft_nonneg r, ?_, gft_integral.1, gft_integral.2, ?_, ?_, ?_⟩
  · intro r hr
    have h1 := gft_le r
    have h2 := gTail_le_milli r hr
    have h3 : Vr 72 ≤ 1 / 10 := by
      unfold Vr
      have : (field finalRow 72 : ℝ) ≤ 1000000000 := by exact_mod_cast last_row_shape.2.1
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : (0 : ℝ) ≤ Vr 173 := by unfold Vr; positivity
    linarith
  · intro t ht r hr
    have := up_conj hinv hTl t ht.le r hr
    have := gTail_pos r
    show excess (Real.exp t) (Real.exp (r * t)) ≤ gft r
    linarith
  · intro r hr
    have h := up_conj hinv hTl 20 le_rfl r hr
    have := gTail_margin r hr
    show excess (Real.exp 20) (Real.exp (r * 20)) ≤ gft r - 3 / 100 * Real.exp (-(20 * (r - 1)))
    linarith
  · intro t ht r hr
    exact low_conj hinv hTl t ht r hr

-- There is a falling tail bound above 21/5 with a small integral, with no hypothesis left.
/-- **THE TAIL, NO HYPOTHESES**: the integral of `ft` is at most `.0385`.
 -/
theorem large_ratio_tail :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 385 / 10000) ∧ WindowBudget.TailBound excessExp ft :=
  htail_bundle_inv (fun a _ => (grid_invariant a).2) (fun a _ => (grid_invariant a).1)

end
end

section -- LowerWindowBound
-- The lower bound of the excess for ratios from 1 to 21/5.

/-!
The lower window: for `t ≥ 20` and `1 ≤ r ≤ 21/5`, `D(r t + log 4, t) ≥ -.3785`, where `D = H / (log 4 · ρ_t) - 1`.
The only user is the closing step, which needs `D ≥ -.37856` there.

Method.  From `e^20` on, `.975 y ≤ θ y ≤ 1.02692 y` (true with room: the new facts give .989661 and 1.010611), so the primes in `(y/4, y]` have reciprocal sum `≥ 1.2997 / log y`
and all of them count in `H T y` when `T ≤ y/4`.  For `r ≤ 5/2` these primes give `t H ≥ 1.2997 / (r + .07) ≥ .5057`.
For `r ≥ 5/2` add the numbers `p m` with `p` a prime in `(e^t, e^(r t / 2)]` (`roughSum_split`): each `m` is counted by the same
bound at `y / p`, and the primes `p` have reciprocal sum `≥ (.975 (r - 2) - .0052) / r`; this gives `t H ≥ .5069`.
Since `log 4 · ρ_t ≤ .793 / t` and `.6215 · .793 < .4929`, `D ≥ -.3785`.
-/

open Finset Chebyshev PrimeWindow

noncomputable section
open Classical

/-- From `e^20` on, `.975 u ≤ θ u ≤ 1.02692 u` (weaker than the new facts, which is all this file needs). -/
theorem theta_band {u : ℝ} (hu : Real.exp 20 ≤ u) : 39 / 40 * u ≤ θ u ∧ θ u ≤ 25673 / 25000 * u := by
  refine ⟨?_, ?_⟩
  · have := WindowStep.theta_lower theta_lower_holds (s := 20) (by norm_num) hu
    norm_num at this ⊢; linarith [Real.exp_pos 20]
  · have := ThetaSharp.theta_upper_twenty u hu
    norm_num at this ⊢; linarith [Real.exp_pos 20]

/-- From `e^20` on, the primes of `(y/4, y]` have reciprocal sum at least `1.2997 / log y`. -/
theorem primes_quarter {y : ℝ} (hy : Real.exp 20 ≤ y / 4) :
    (12997 / 10000 : ℝ) / Real.log y ≤ ∑ p ∈ primesIn (y / 4) y, (1 : ℝ) / p := by
  have h1 : 1 < y / 4 := by linarith [WindowStep.exp20_ge]
  have hθ : ∀ u : ℝ, y / 4 ≤ u → u ≤ y → 39 / 40 * u ≤ θ u ∧ θ u ≤ 25673 / 25000 * u :=
    fun u hu1 _ => theta_band (hy.trans hu1)
  have h := prime_inv_sum_lower h1 (by linarith) hθ
  have hy0 : y ≠ 0 := by linarith [Real.exp_pos 20]
  rw [show y / (y / 4) = 4 by field_simp] at h
  have h4 : (1.38629 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    norm_num at this ⊢; linarith
  refine le_trans ?_ h
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by linarith)).le

/-- For `T ≤ y / 4`, `H T y ≥ 1.2997 / log y`. -/
theorem H_ge {T y : ℝ} (hy : Real.exp 20 ≤ y / 4) (hT : T ≤ y / 4) :
    (12997 / 10000 : ℝ) / Real.log y ≤ roughSum T y := by
  refine (primes_quarter hy).trans ?_
  have hy0 : 0 ≤ y := by linarith [Real.exp_pos 20]
  unfold roughSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1, h2, hpr⟩ := mem_primesIn (by linarith [Real.exp_pos 20]) hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpr.two_le, (Nat.le_floor_iff hy0).2 h2⟩, by linarith, fun q hq hqp => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq hpr).1 hqp]; linarith
  · intros; positivity

/-- The final numeric check on `[5/2, 21/5]`. -/
theorem window_numbers {r : ℝ} (h1 : 5 / 2 ≤ r) (h2 : r ≤ 21 / 5) :
    (4929 / 10000 : ℝ) ≤ 12997 / 10000 / (r + 7 / 100) +
      12997 / 10000 / (r - 1 + 7 / 100) * ((39 / 40 * (r - 2) - 52 / 10000) / r) := by
  have hr : 0 < r := by linarith
  have e1 : 0 < r + 7 / 100 := by linarith
  have e2 : 0 < r - 1 + 7 / 100 := by linarith
  rw [div_mul_div_comm, div_add_div _ _ e1.ne' (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg hr.le (sub_nonneg.2 h1),
    mul_nonneg hr.le (sub_nonneg.2 h2), mul_nonneg (mul_nonneg hr.le hr.le) (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg hr.le hr.le) (sub_nonneg.2 h1)]

/-- Partner bound: for a prime `p` in `(e^t, E]`, `E = e^(r t / 2)`, `y = 4 E²`, the numbers `p m` counted in `H` at `y`
have `H (p - 1/2) (y / p) ≥ 1.2997 / ((r - .93) t)`. -/
theorem partner_bound {t r y E p : ℝ} (ht : 20 ≤ t) (hlog : Real.log y = r * t + Real.log 4)
    (hy4 : y = 4 * (E * E)) (hE20 : Real.exp 20 ≤ E) (hp1 : Real.exp t < p) (hp2 : p ≤ E) :
    12997 / 10000 / ((r - 1 + 7 / 100) * t) ≤ roughSum (p - 1 / 2) (y / p) := by
  have hp0 : 0 < p := lt_trans (Real.exp_pos _) hp1
  have hE0 : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hE20
  have hlo : (1.38629 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    norm_num at this ⊢; linarith
  have hhi : Real.log 4 ≤ 13863 / 10000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at this ⊢; linarith
  have hEp : E ≤ y / p / 4 := by
    rw [hy4, div_div, le_div_iff₀ (by positivity)]; nlinarith
  have hq4 : Real.exp 20 ≤ y / p / 4 := hE20.trans hEp
  have hqT : p - 1 / 2 ≤ y / p / 4 := by linarith
  have hlp : t < Real.log p := (Real.lt_log_iff_exp_lt hp0).2 hp1
  have hy0 : 0 < y := by rw [hy4]; positivity
  have hlg : Real.log (y / p) ≤ (r - 1 + 7 / 100) * t := by
    rw [Real.log_div hy0.ne' hp0.ne', hlog]; nlinarith
  have hE1 : 1 ≤ E := (Real.one_le_exp (by norm_num)).trans hE20
  have hg0 : 0 < Real.log (y / p) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hp0, hy4]; nlinarith [mul_le_mul_of_nonneg_left hE1 hE0.le]
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) hg0 hlg) (H_ge hq4 hqT)

/-- The primes `p ∈ (e^t, E]` give the numbers `p m`, `m` counted by the partner bound. -/
theorem second_sum_lower {t r y E : ℝ} (ht : 20 ≤ t) (hr : 5 / 2 < r) (hlog : Real.log y = r * t + Real.log 4)
    (hy4 : y = 4 * (E * E)) (hE : E = Real.exp (r * t / 2)) :
    12997 / 10000 / ((r - 1 + 7 / 100) * t) * ((39 / 40 * (r - 2) - 52 / 10000) / r) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ y),
        (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (y / p) := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hE20 : Real.exp 20 ≤ E := hE ▸ Real.exp_le_exp.2 (by nlinarith)
  have hEt : Real.exp t ≤ E := hE ▸ Real.exp_le_exp.2 (by nlinarith)
  have hE0 : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hE20
  have hE1 : 1 ≤ E := (Real.one_le_exp (by norm_num)).trans hE20
  have hc : 0 < 12997 / 10000 / ((r - 1 + 7 / 100) * t) := by
    have : 0 < r - 1 + 7 / 100 := by linarith
    positivity
  have hPb : (39 / 40 * (r - 2) - 52 / 10000) / r ≤ ∑ p ∈ primesIn (Real.exp t) E, (1 : ℝ) / p := by
    have hθ : ∀ u : ℝ, Real.exp t ≤ u → u ≤ E → 39 / 40 * u ≤ θ u ∧ θ u ≤ 25673 / 25000 * u :=
      fun u hu1 _ => theta_band ((Real.exp_le_exp.2 ht).trans hu1)
    have h := prime_inv_sum_lower (Real.one_lt_exp_iff.2 ht0) hEt hθ
    rw [Real.log_div hE0.ne' (Real.exp_pos _).ne', Real.log_exp,
      show Real.log E = r * t / 2 by rw [hE, Real.log_exp]] at h
    refine le_trans ?_ h
    rw [div_le_div_iff₀ hr0 (by positivity)]
    nlinarith [mul_nonneg hr0.le (sub_nonneg.2 ht)]
  calc 12997 / 10000 / ((r - 1 + 7 / 100) * t) * ((39 / 40 * (r - 2) - 52 / 10000) / r)
      ≤ 12997 / 10000 / ((r - 1 + 7 / 100) * t) * ∑ p ∈ primesIn (Real.exp t) E, (1 : ℝ) / p :=
        mul_le_mul_of_nonneg_left hPb hc.le
    _ = ∑ p ∈ primesIn (Real.exp t) E, 12997 / 10000 / ((r - 1 + 7 / 100) * t) * ((1 : ℝ) / p) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ primesIn (Real.exp t) E, (1 : ℝ) / p * roughSum ((p : ℝ) - 1 / 2) (y / p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2, hpr⟩ := mem_primesIn (Real.exp_pos _).le hp
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (partner_bound ht hlog hy4 hE20 h1 h2) (by positivity)
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => ?_
        · intro p hp
          obtain ⟨h1, h2, hpr⟩ := mem_primesIn (Real.exp_pos _).le hp
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos _) h1
          have hy0 : 0 ≤ y := by rw [hy4]; positivity
          have hpp : (p : ℝ) * p ≤ y := by
            have := mul_le_mul h2 h2 hp0.le hE0.le
            rw [hy4]; nlinarith [mul_pos hE0 hE0]
          exact ⟨⟨hpr.two_le, (Nat.le_floor_iff hy0).2 (by rw [hy4]; nlinarith [mul_le_mul_of_nonneg_left hE1 hE0.le, mul_pos hE0 hE0])⟩,
            hpr, h1, hpp⟩
        · exact mul_nonneg (by positivity) (roughSum_nonneg _ _)

/-- `t H ≥ .4929` for `t ≥ 20`, `1 ≤ r ≤ 21/5`. -/
theorem H_window_lower {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r) (hr2 : r ≤ 21 / 5) :
    (4929 / 10000 : ℝ) / t ≤ roughSum (Real.exp t) (Real.exp (r * t + Real.log 4)) := by
  have ht0 : 0 < t := by linarith
  have hlo : (1.38629 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    norm_num at this ⊢; linarith
  have hhi : Real.log 4 ≤ 13863 / 10000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at this ⊢; linarith
  have hEy : Real.exp (r * t + Real.log 4) = 4 * Real.exp (r * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hrt : 20 ≤ r * t := by nlinarith
  have hq : Real.exp (r * t + Real.log 4) / 4 = Real.exp (r * t) := by rw [hEy]; ring
  have hq20 : Real.exp 20 ≤ Real.exp (r * t + Real.log 4) / 4 := by
    rw [hq]; exact Real.exp_le_exp.2 hrt
  have hTq : Real.exp t ≤ Real.exp (r * t + Real.log 4) / 4 := by
    rw [hq]; exact Real.exp_le_exp.2 (by nlinarith)
  have hP := H_ge hq20 hTq
  rw [Real.log_exp] at hP
  rcases le_or_gt r (5 / 2) with h | h
  · refine le_trans ?_ hP
    rw [div_le_div_iff₀ ht0 (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) ht0.le]
  · have hlog : Real.log (Real.exp (r * t + Real.log 4)) = r * t + Real.log 4 := Real.log_exp _
    have hE2 : Real.exp (r * t / 2) * Real.exp (r * t / 2) = Real.exp (r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy4 : Real.exp (r * t + Real.log 4) = 4 * (Real.exp (r * t / 2) * Real.exp (r * t / 2)) := by
      rw [hE2]; exact hEy
    have hS2 := second_sum_lower ht h hlog hy4 rfl
    have hdec := roughSum_split (Real.exp t) (Real.exp (r * t + Real.log 4)) (Real.exp_pos _).le
      (Real.exp_pos _).le
    have hS1 : 12997 / 10000 / (r * t + Real.log 4) ≤
        ∑ p ∈ (Finset.Icc 2 ⌊Real.exp (r * t + Real.log 4)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Real.exp t < (p : ℝ) ∧
            Real.exp (r * t + Real.log 4) < 4 * (p : ℝ)), (1 : ℝ) / p := by
      have h := primes_quarter hq20
      rw [hlog] at h
      refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity)
      intro p hp
      obtain ⟨h1, h2, hpr⟩ := mem_primesIn (by positivity) hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hy0 : 0 ≤ Real.exp (r * t + Real.log 4) := (Real.exp_pos _).le
      exact ⟨⟨hpr.two_le, (Nat.le_floor_iff hy0).2 h2⟩, hpr, lt_of_le_of_lt hTq h1, by linarith⟩
    have hr0 : 0 < r := by linarith
    have hne1 : r + 7 / 100 ≠ 0 := by positivity
    have hne2 : r - 1 + 7 / 100 ≠ 0 := by
      have : 0 < r - 1 + 7 / 100 := by linarith
      exact this.ne'
    have hfin : (4929 / 10000 : ℝ) / t ≤ 12997 / 10000 / ((r + 7 / 100) * t) +
        12997 / 10000 / ((r - 1 + 7 / 100) * t) * ((39 / 40 * (r - 2) - 52 / 10000) / r) := by
      have e : 12997 / 10000 / ((r + 7 / 100) * t) +
          12997 / 10000 / ((r - 1 + 7 / 100) * t) * ((39 / 40 * (r - 2) - 52 / 10000) / r) =
          (12997 / 10000 / (r + 7 / 100) + 12997 / 10000 / (r - 1 + 7 / 100) *
            ((39 / 40 * (r - 2) - 52 / 10000) / r)) / t := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (window_numbers h.le hr2) ht0.le
    have hS1' : 12997 / 10000 / ((r + 7 / 100) * t) ≤ 12997 / 10000 / (r * t + Real.log 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    rw [hdec]
    linarith

-- The excess is at least -0.3785 for ratios from 1 to 21/5 and times from 20 on.
/-- The lower window: `D(r t + log 4, t) ≥ -.3785` for `t ≥ 20`, `1 ≤ r ≤ 21/5`. -/
theorem low_window {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r) (hr2 : r ≤ 21 / 5) :
    -(3785 / 10000 : ℝ) ≤ excessExp (r * t + Real.log 4) t := by
  have ht0 : 0 < t := by linarith
  have key := H_window_lower ht hr1 hr2
  have hrho := LibraryBridge.mertensProduct_upper t ht
  have hpos : 0 < Real.log 4 * mertensProduct t := lt_of_lt_of_le (by positivity) (LibraryBridge.mertensProduct_lower t ht)
  unfold excessExp
  have h6 : (6215 / 10000 : ℝ) ≤ roughSum (Real.exp t) (Real.exp (r * t + Real.log 4)) /
      (Real.log 4 * mertensProduct t) := by
    rw [le_div_iff₀ hpos]
    calc (6215 / 10000 : ℝ) * (Real.log 4 * mertensProduct t) ≤ 6215 / 10000 * (793 / 1000 / t) := by gcongr
      _ ≤ 4929 / 10000 / t := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) ht0.le
      _ ≤ _ := key
  linarith

end
end

section -- FirstLayerLog
-- The first layer of the prime recursion, bounded in logarithmic form.

/-!
The first layer of the Buchstab recursion in logarithmic form: `firstLayerLog` bounds it in `t`, and `firstLayerQ` is its value
at the upper end of `log 4`, for the kernel checks.
-/

-- The bound of the first prime layer in logarithmic form.
/-- the log-form first layer, bounded in `t`: `firstLayerLog bu a = (bu/a) (1 + y/2 + y^2/3 + y^3/4 + y^4/(1-y))`, `y = bu/(20 a)`. -/
noncomputable def firstLayerLog (bu a : ℝ) : ℝ :=
  (bu / a) * (1 + bu / (20 * a) / 2 + (bu / (20 * a)) ^ 2 / 3 + (bu / (20 * a)) ^ 3 / 4 +
    (bu / (20 * a)) ^ 4 / (1 - bu / (20 * a)))

section T41a
open Finset PrimeWindow
noncomputable section
open Classical

-- The first prime layer of a window is at most that bound.
/-- the log-form first layer: `t * (A2p log(z/(z-b)) + (A2p-A1p)/(z-b)) <= A2p firstLayerLog + (A2p-A1p)/(a - bu/20)` at `z = r t`. -/
theorem first_layer_log_le {t r a b bu A1p A2p : ℝ} (hb0 : 0 < b) (hbu : b ≤ bu) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hA2p : 0 ≤ A2p) (hδp : 0 ≤ A2p - A1p) :
    t * (A2p * (Real.log (r * t) - Real.log (r * t - b)) + (A2p - A1p) / (r * t - b)) ≤
      A2p * firstLayerLog bu a + (A2p - A1p) / (a - bu / 20) := by
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hzb : 0 < z - b := by rw [hz]; nlinarith
  have hP0 : 0 < a - bu / 20 := by linarith
  have htz : t / (z - b) ≤ 1 / (a - bu / 20) := by
    rw [div_le_div_iff₀ hzb hP0]
    have : t * (a - bu / 20) ≤ 1 * (z - b) := by
      rw [hz]; nlinarith
    linarith
  have hz0 : 0 < z := by rw [hz]; nlinarith
  have ha0 : 0 < a := by linarith
  have hbu0 : 0 < bu := by linarith
  set u := b / z with hu
  have hu0 : 0 ≤ u := div_nonneg hb0.le hz0.le
  set y := bu / (20 * a) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have huy : u ≤ y := by
    rw [hu, hy, div_le_div_iff₀ hz0 (by positivity)]
    have h20 : 20 * a ≤ z := by rw [hz]; nlinarith
    nlinarith
  have hu1 : u < 1 := lt_of_le_of_lt huy hy1
  have htu : t * u ≤ bu / a := by
    rw [hu, ← mul_div_assoc, div_le_div_iff₀ hz0 ha0]
    have h1 : b * a ≤ bu * r := mul_le_mul hbu har (by linarith) (by linarith)
    rw [hz]; nlinarith [mul_le_mul_of_nonneg_left h1 ht0.le]
  have hlog : Real.log z - Real.log (z - b) = -Real.log (1 - u) := by
    have h1 : 1 - u = (z - b) / z := by rw [hu]; field_simp
    rw [h1, Real.log_div (by linarith) hz0.ne']; ring
  have hser := WindowStep.neg_log_le_series hu0 hu1
  have hu1' : 0 < 1 - u := by linarith
  have hy1' : 0 < 1 - y := by linarith
  have hP : (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) ≤
      (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by
    have h2 := pow_le_pow_left₀ hu0 huy 2
    have h3 := pow_le_pow_left₀ hu0 huy 3
    have h4 : u ^ 4 / (1 - u) ≤ y ^ 4 / (1 - y) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu0 huy 4) hy1' (by linarith)
    linarith
  have hPnn : 0 ≤ 1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u) := by positivity
  have hQ0 : 0 ≤ bu / a := by positivity
  have hser2 : t * (-Real.log (1 - u)) ≤ firstLayerLog bu a := by
    have e5 : u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / (1 - u) =
        u * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) := by ring
    rw [e5] at hser
    calc t * (-Real.log (1 - u)) ≤ t * (u * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u))) :=
          mul_le_mul_of_nonneg_left hser ht0.le
      _ = (t * u) * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) := by ring
      _ ≤ (bu / a) * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) :=
          mul_le_mul htu hP hPnn hQ0
      _ = firstLayerLog bu a := by simp only [firstLayerLog, hy]
  rw [hlog]
  have e : t * (A2p * -Real.log (1 - u) + (A2p - A1p) / (z - b)) =
      A2p * (t * (-Real.log (1 - u))) + (A2p - A1p) * (t / (z - b)) := by ring
  rw [e]
  have h1 : A2p * (t * (-Real.log (1 - u))) ≤ A2p * firstLayerLog bu a :=
    mul_le_mul_of_nonneg_left hser2 hA2p
  have h2 : (A2p - A1p) * (t / (z - b)) ≤ (A2p - A1p) * (1 / (a - bu / 20)) :=
    mul_le_mul_of_nonneg_left htz hδp
  have h3 : (A2p - A1p) * (1 / (a - bu / 20)) = (A2p - A1p) / (a - bu / 20) := by ring
  linarith

end
end T41a

namespace WindowStep

-- The same bound over the rationals, for kernel checks.
/-- `firstLayerLog logFourUp a` over the rationals. -/
def firstLayerQ (a : ℚ) : ℚ :=
  (logFourUp / a) * (1 + logFourUp / (20 * a) / 2 + (logFourUp / (20 * a)) ^ 2 / 3 + (logFourUp / (20 * a)) ^ 3 / 4 +
    (logFourUp / (20 * a)) ^ 4 / (1 - logFourUp / (20 * a)))

end WindowStep
end

section -- UpperWindowStep
-- One step of the recursion that carries a window bound from ratios up to R to ratios up to R+1.

/-!
# UpperWindowStep: one recursion step for the windows above 2.
If `t * H(e^t)(e^(w t)) <= c (1 + f w)` is known for `1 <= w <= R` (`f` a step function made of drops), then the
same kind of bound follows for `w` up to `R + 1`: split `H` by the least prime factor, bound the first layer by the
log form and the second layer prime by prime by the known bound, and add up with Abel summation.
-/

open Finset PrimeWindow Chebyshev

namespace UpperWindow

/-- Abel summation for the weight `1 / (u log^2 u)` over the primes in `(e^a, e^m]`. -/
theorem piece_sum_le {a m A1 A2 : ℝ} (ha : 1 < a) (ham : a ≤ m)
    (hθ : ∀ y : ℝ, Real.exp a ≤ y → A1 * y ≤ θ y ∧ θ y ≤ A2 * y) :
    ∑ p ∈ primesIn (Real.exp a) (Real.exp m), Real.log p * (p * Real.log p ^ 2)⁻¹ ≤
      (A2 - A1) / a ^ 2 + A2 * (1 / a - 1 / m) := by
  have hx : 0 < Real.exp a := Real.exp_pos a
  have hxy : Real.exp a ≤ Real.exp m := Real.exp_le_exp.2 ham
  have hl : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), 0 < u ∧ 1 < Real.log u := by
    intro u hu
    have := Real.log_le_log hx hu.1
    rw [Real.log_exp] at this
    exact ⟨lt_of_lt_of_le hx hu.1, by linarith⟩
  have key := (weighted_prime_sum_bounds (A1 := A1) (A2 := A2) (fun u => (u * Real.log u ^ 2)⁻¹)
    (fun u => -(Real.log u ^ 2 + 2 * Real.log u) / (u * Real.log u ^ 2) ^ 2)
    (fun u => -(Real.log u)⁻¹) hx hxy ?_ ?_ ?_ ?_ ?_ (fun u hu1 hu2 => hθ u hu1)).1
  · have e1 : Real.exp a * (Real.exp a * Real.log (Real.exp a) ^ 2)⁻¹ = 1 / a ^ 2 := by
      rw [Real.log_exp]; field_simp
    rw [e1, Real.log_exp, Real.log_exp] at key
    refine key.trans (le_of_eq ?_)
    ring
  · intro u hu
    obtain ⟨h0, h1⟩ := hl u hu
    have hu0 : u ≠ 0 := h0.ne'
    have hL : Real.log u ≠ 0 := by linarith
    have h2 : HasDerivAt (fun u : ℝ => u * Real.log u ^ 2)
        (1 * Real.log u ^ 2 + u * (↑2 * Real.log u ^ (2 - 1) * u⁻¹)) u :=
      (hasDerivAt_id u).mul ((Real.hasDerivAt_log hu0).pow 2)
    have h3 := h2.inv (mul_ne_zero hu0 (pow_ne_zero 2 hL))
    refine h3.congr_deriv ?_
    field_simp
    ring
  · have hlc : ContinuousOn Real.log (Set.Icc (Real.exp a) (Real.exp m)) :=
      Real.continuousOn_log.mono (fun u hu => (hl u hu).1.ne')
    have n1 : ContinuousOn (fun u => -(Real.log u ^ 2 + 2 * Real.log u))
        (Set.Icc (Real.exp a) (Real.exp m)) :=
      ((hlc.pow 2).add (continuousOn_const.mul hlc)).neg
    have n2 : ContinuousOn (fun u : ℝ => (u * Real.log u ^ 2) ^ 2)
        (Set.Icc (Real.exp a) (Real.exp m)) :=
      (continuousOn_id.mul (hlc.pow 2)).pow 2
    refine n1.div n2 (fun u hu => ?_)
    obtain ⟨h0, h1⟩ := hl u hu
    have : 0 < u * Real.log u ^ 2 := by positivity
    positivity
  · intro u hu
    obtain ⟨h0, h1⟩ := hl u hu
    have hu0 : u ≠ 0 := h0.ne'
    have hL : Real.log u ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hu0).inv hL
    refine this.neg.congr_deriv ?_
    field_simp
  · intro u hu
    obtain ⟨h0, h1⟩ := hl u hu
    exact inv_nonneg.2 (by positivity)
  · intro u hu
    obtain ⟨h0, h1⟩ := hl u hu
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by nlinarith)) (sq_nonneg _)

-- Says that a step function bounds the rough sum for all times and ratios in a range.
/-- `t * H(e^t)(e^(w t)) <= c (1 + f w)` for `t >= T0`, `1 <= w <= R`, with `c = .77077`. -/
def Bound (f : ℝ → ℝ) (T0 R : ℝ) : Prop :=
  ∀ t w : ℝ, T0 ≤ t → 1 ≤ w → w ≤ R →
    t * roughSum (Real.exp t) (Real.exp (w * t)) ≤ 77077 / 100000 * (1 + f w)

-- The step function given by a base value and a list of drops.
/-- The step function with base value `b` and, for each `(v, d)` of the list, a drop `d` on `w < v`. -/
noncomputable def drops (b : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => b
  | (v, d) :: L, w => (if w < v then d else 0) + drops b L w

/-- `log p` is within `1e-8` (relatively) of the level `log T` used for the inner window. -/
theorem log_prime_close {t : ℝ} {p : ℕ} (ht : 20 ≤ t) (hpt : Real.exp t < p) (T : ℝ)
    (hT : (p : ℝ) - 1 / 2 ≤ T) (hTt : Real.exp t ≤ T) :
    Real.log p ≤ (1 + 1 / 10 ^ 8) * Real.log T := by
  have hE : (485000000 : ℝ) ≤ Real.exp 20 := WindowStep.exp20_ge
  have hp : (485000000 : ℝ) < p := by linarith [Real.exp_le_exp.2 ht]
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 < (p : ℝ) - 1 / 2 := by linarith
  have h1 : Real.log (p - 1 / 2) ≤ Real.log T := Real.log_le_log hq hT
  have h2 : Real.log p - Real.log (p - 1 / 2) ≤ p / (p - 1 / 2) - 1 := by
    rw [← Real.log_div hp0.ne' hq.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hp0 hq)
  have h3 : (p : ℝ) / (p - 1 / 2) - 1 ≤ 1 / 10 ^ 8 := by
    rw [div_sub_one hq.ne', div_le_div_iff₀ hq (by norm_num)]
    norm_num; linarith
  have h4 : 20 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos t) hTt
    rw [Real.log_exp] at this; linarith
  linarith

open Classical in
/-- The inner window of a prime `p`: `H(p - 1/2)(e^z / p)` is `H(T')(e^z / p)` with `T' = max (e^t) (p - 1/2)`. -/
theorem inner_rough_eq {t : ℝ} {p : ℕ} (hpt : Real.exp t < p) (x : ℝ) :
    roughSum ((p : ℝ) - 1 / 2) x = roughSum (max (Real.exp t) ((p : ℝ) - 1 / 2)) x := by
  unfold roughSum
  refine Finset.sum_congr (Finset.filter_congr fun m _ => and_congr_right fun _ => ?_) (fun _ _ => rfl)
  constructor
  · intro h q hq hqm
    have h1 := h q hq hqm
    have h2 : p ≤ q := (half_lt_iff_le p q).1 h1
    exact max_lt (lt_of_lt_of_le hpt (by exact_mod_cast h2)) h1
  · intro h q hq hqm
    exact lt_of_le_of_lt (le_max_right _ _) (h q hq hqm)

/-- The bound for one prime `p` of the second layer, from the bound `Bound f 20 R` for the inner window. -/
theorem inner_le {f : ℝ → ℝ} {R t z : ℝ} {p : ℕ}
    (hS : Bound f 20 R) (hf : ∀ w w' : ℝ, 1 ≤ w → w ≤ w' → f w' ≤ f w) (hR : 1 ≤ R)
    (ht : 20 ≤ t) (hzR : z ≤ (R + 1) * t) (hp : p.Prime) (hpt : Real.exp t < p)
    (hpz : (p : ℝ) * p ≤ Real.exp z) :
    t * ((1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (Real.exp z / p)) ≤
      (1 + 1 / 10 ^ 8) * (77077 / 100000) *
        (t * (Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹)) * (1 + f (z / Real.log p - 1)) := by
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hpt
  have hs : t < Real.log p := by
    have := Real.log_lt_log (Real.exp_pos t) hpt
    rwa [Real.log_exp] at this
  have hs2 : 2 * Real.log p ≤ z := by
    have := Real.log_le_log (mul_pos hp0 hp0) hpz
    rw [Real.log_exp, Real.log_mul hp0.ne' hp0.ne'] at this
    linarith
  set s := Real.log p with hsdef
  have hs0 : 0 < s := by linarith
  set T := max (Real.exp t) ((p : ℝ) - 1 / 2) with hTdef
  have hTt : Real.exp t ≤ T := le_max_left _ _
  have hTp : (p : ℝ) - 1 / 2 ≤ T := le_max_right _ _
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos t) hTt
  set t' := Real.log T with ht'def
  have ht1 : t ≤ t' := by
    have := Real.log_le_log (Real.exp_pos t) hTt
    rwa [Real.log_exp] at this
  have ht2 : t' ≤ s := by
    refine Real.log_le_log hTpos (max_le hpt.le (by linarith))
  have ht'0 : 0 < t' := by linarith
  have hclose : s ≤ (1 + 1 / 10 ^ 8) * t' := log_prime_close ht hpt T hTp hTt
  set w' := (z - s) / t' with hw'
  have hw't : w' * t' = z - s := by rw [hw']; field_simp
  have hw1 : 1 ≤ w' := by
    rw [hw', le_div_iff₀ ht'0]; linarith
  have hwR : w' ≤ R := by
    rw [hw', div_le_iff₀ ht'0]; nlinarith
  have hH := hS t' w' (by linarith) hw1 hwR
  have e1 : Real.exp t' = T := Real.exp_log hTpos
  have e2 : Real.exp (w' * t') = Real.exp z / p := by
    rw [hw't, Real.exp_sub, hsdef, Real.exp_log hp0]
  rw [e1, e2, ← inner_rough_eq hpt] at hH
  set X := roughSum ((p : ℝ) - 1 / 2) (Real.exp z / p) with hX
  have hX0 : 0 ≤ X := roughSum_nonneg _ _
  have hω1 : 1 ≤ z / s - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
  have hωw : z / s - 1 ≤ w' := by
    have : z / s - 1 = (z - s) / s := by field_simp
    rw [this, hw']
    exact div_le_div_of_nonneg_left (by linarith) ht'0 ht2
  have hfw := hf _ _ hω1 hωw
  set K := 77077 / 100000 * (1 + f (z / s - 1)) with hK
  have hK1 : t' * X ≤ K := by
    refine hH.trans ?_
    rw [hK]; nlinarith
  have hXs : X * s ≤ (1 + 1 / 10 ^ 8) * K := by
    have h0 : 0 ≤ t' * X := by positivity
    nlinarith
  have hsp : 0 < s * p := mul_pos hs0 hp0
  have hrew : (1 + 1 / 10 ^ 8) * (77077 / 100000) *
        (t * (s * ((p : ℝ) * s ^ 2)⁻¹)) * (1 + f (z / s - 1)) =
      t / (p * s) * ((1 + 1 / 10 ^ 8) * K) := by
    rw [hK]; field_simp
  rw [hrew]
  calc t * (1 / (p : ℝ) * X) = t / (p * s) * (X * s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hXs (by positivity)

-- The value of one piece of the second layer of the recursion.
/-- The value at `r` of one piece of the second layer, `u = min (v + 1) r`. -/
noncomputable def piece (A1 A2 r u : ℝ) : ℝ := A2 * (u - 2) / r + (A2 - A1) * u ^ 2 / (20 * r ^ 2)

-- The bound of the second layer, built from the drops.
/-- The second layer bound: base value `b` and drops `(v, d)`. -/
noncomputable def layerBound (A1 A2 r b : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => b * piece A1 A2 r r
  | (v, d) :: L => d * piece A1 A2 r (min (v + 1) r) + layerBound A1 A2 r b L

theorem mem_pw_of {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) (h1 : x < p) (h2 : (p : ℝ) ≤ y) :
    p ∈ primesIn x y := by
  unfold primesIn
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(Nat.floor_lt hx).2 h1, (Nat.le_floor_iff (hx.trans (h1.le.trans h2 |>.trans' le_rfl))).2 h2⟩, hp⟩

theorem piece_le {A1 A2 t r v : ℝ} (ht : 20 ≤ t) (hr : 2 ≤ r) (hv : 1 ≤ v) (hδ : 0 ≤ A2 - A1)
    (hθ : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ θ y ∧ θ y ≤ A2 * y) :
    t * ∑ p ∈ primesIn (Real.exp (max t (r * t / (v + 1)))) (Real.exp (r * t / 2)),
        Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ ≤ piece A1 A2 r (min (v + 1) r) := by
  have ht0 : 0 < t := by linarith
  have hv1 : 0 < v + 1 := by linarith
  have hle : r * t / (v + 1) ≤ r * t / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hle2 : max t (r * t / (v + 1)) ≤ r * t / 2 := max_le (by nlinarith) hle
  have h := piece_sum_le (A1 := A1) (A2 := A2) (a := max t (r * t / (v + 1))) (m := r * t / 2)
    (by linarith [le_max_left t (r * t / (v + 1))]) hle2
    (fun y hy => hθ y (le_trans (Real.exp_le_exp.2 (by linarith [le_max_left t (r * t / (v + 1))])) hy))
  refine (mul_le_mul_of_nonneg_left h ht0.le).trans ?_
  unfold piece
  rcases le_total r (v + 1) with hrv | hrv
  · have e1 : r * t / (v + 1) ≤ t := by rw [div_le_iff₀ hv1]; nlinarith
    rw [max_eq_left e1, min_eq_right hrv]
    have : (A2 - A1) / t ≤ (A2 - A1) / 20 := div_le_div_of_nonneg_left hδ (by norm_num) ht
    have e2 : t * ((A2 - A1) / t ^ 2 + A2 * (1 / t - 1 / (r * t / 2))) =
        (A2 - A1) / t + A2 * (r - 2) / r := by field_simp
    rw [e2]
    have e3 : (A2 - A1) * r ^ 2 / (20 * r ^ 2) = (A2 - A1) / 20 := by field_simp
    linarith
  · have e1 : t ≤ r * t / (v + 1) := by rw [le_div_iff₀ hv1]; nlinarith
    rw [max_eq_right e1, min_eq_left hrv]
    have hr0 : 0 < r := by linarith
    have e2 : t * ((A2 - A1) / (r * t / (v + 1)) ^ 2 + A2 * (1 / (r * t / (v + 1)) - 1 / (r * t / 2))) =
        (A2 - A1) * (v + 1) ^ 2 / (r ^ 2 * t) + A2 * (v + 1 - 2) / r := by field_simp
    rw [e2]
    have : (A2 - A1) * (v + 1) ^ 2 / (r ^ 2 * t) ≤ (A2 - A1) * (v + 1) ^ 2 / (20 * r ^ 2) := by
      rw [mul_comm (r ^ 2) t]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith

theorem layer_sum_le {A1 A2 t r b : ℝ} {L : List (ℝ × ℝ)} (ht : 20 ≤ t) (hr : 2 ≤ r) (hb : 0 ≤ b)
    (hL : ∀ q ∈ L, 1 ≤ q.1 ∧ 0 ≤ q.2) (hδ : 0 ≤ A2 - A1)
    (hθ : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ θ y ∧ θ y ≤ A2 * y) :
    t * ∑ p ∈ primesIn (Real.exp t) (Real.exp (r * t / 2)),
        Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ * drops b L (r * t / Real.log p - 1) ≤
      layerBound A1 A2 r b L := by
  have ht0 : 0 < t := by linarith
  induction L with
  | nil =>
    have h := piece_le (A1 := A1) (A2 := A2) (t := t) (r := r) (v := r - 1) ht hr (by linarith) hδ hθ
    have e : max t (r * t / (r - 1 + 1)) = t := by
      rw [sub_add_cancel, mul_div_cancel_left₀ _ (by linarith : r ≠ 0)]; exact max_self t
    rw [e, show min (r - 1 + 1) r = r by rw [sub_add_cancel]; exact min_self r] at h
    simp only [drops, layerBound]
    rw [← Finset.sum_mul]
    calc t * ((∑ p ∈ primesIn (Real.exp t) (Real.exp (r * t / 2)),
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) * b) =
        b * (t * ∑ p ∈ primesIn (Real.exp t) (Real.exp (r * t / 2)),
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hb
  | cons q L ih =>
    obtain ⟨v, d⟩ := q
    obtain ⟨hv, hd⟩ := hL (v, d) (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [drops, layerBound]
    set P := primesIn (Real.exp t) (Real.exp (r * t / 2)) with hP
    have hsplit : ∑ p ∈ P, Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ *
          ((if r * t / Real.log p - 1 < v then d else 0) + drops b L (r * t / Real.log p - 1)) =
        ∑ p ∈ P, Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ * (if r * t / Real.log p - 1 < v then d else 0) +
        ∑ p ∈ P, Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ * drops b L (r * t / Real.log p - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [hsplit, mul_add]
    refine add_le_add ?_ ih'
    have hv1 : 0 < v + 1 := by linarith
    have hpc := piece_le (A1 := A1) (A2 := A2) (t := t) (r := r) (v := v) ht hr hv hδ hθ
    have e : ∑ p ∈ P, Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ *
          (if r * t / Real.log p - 1 < v then d else 0) =
        d * ∑ p ∈ P.filter (fun p : ℕ => r * t / Real.log p - 1 < v),
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> simp [mul_comm]
    rw [e]
    have hsub : P.filter (fun p : ℕ => r * t / Real.log p - 1 < v) ⊆
        primesIn (Real.exp (max t (r * t / (v + 1)))) (Real.exp (r * t / 2)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp1, hq⟩ := hp
      obtain ⟨h1, h2, h3⟩ := mem_primesIn (Real.exp_pos t).le hp1
      have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
      have hs : t < Real.log p := by
        have := Real.log_lt_log (Real.exp_pos t) h1
        rwa [Real.log_exp] at this
      have hq' : r * t / (v + 1) < Real.log p := by
        have h5 : r * t / Real.log p < v + 1 := by linarith
        rw [div_lt_iff₀ (by linarith)] at h5
        rw [div_lt_iff₀ hv1]; linarith
      refine mem_pw_of (Real.exp_pos _).le h3 ?_ h2
      exact (Real.exp_lt_exp.2 (max_lt hs hq')).trans_eq (Real.exp_log hp0)
    calc t * (d * ∑ p ∈ P.filter (fun p : ℕ => r * t / Real.log p - 1 < v),
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) ≤
        d * (t * ∑ p ∈ primesIn (Real.exp (max t (r * t / (v + 1)))) (Real.exp (r * t / 2)),
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) := by
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht0.le) hd
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpc hd

theorem drops_one_add (b : ℝ) (L : List (ℝ × ℝ)) (w : ℝ) : drops (1 + b) L w = 1 + drops b L w := by
  induction L with
  | nil => rfl
  | cons q L ih => obtain ⟨v, d⟩ := q; simp only [drops, ih]; ring

theorem drops_nonneg {b : ℝ} (hb : 0 ≤ b) {L : List (ℝ × ℝ)} (hL : ∀ q ∈ L, 0 ≤ q.2) (w : ℝ) :
    0 ≤ drops b L w := by
  induction L with
  | nil => exact hb
  | cons q L ih =>
    obtain ⟨v, d⟩ := q
    have := ih (fun q hq => hL q (by simp [hq]))
    have hd := hL (v, d) (by simp)
    simp only [drops]
    split_ifs <;> simp at hd ⊢ <;> linarith

theorem drops_anti (b : ℝ) {L : List (ℝ × ℝ)} (hL : ∀ q ∈ L, 0 ≤ q.2) {w w' : ℝ} (h : w ≤ w') :
    drops b L w' ≤ drops b L w := by
  induction L with
  | nil => exact le_rfl
  | cons q L ih =>
    obtain ⟨v, d⟩ := q
    have := ih (fun q hq => hL q (by simp [hq]))
    have hd : 0 ≤ d := hL (v, d) (by simp)
    simp only [drops]
    split_ifs <;> first | linarith | (exfalso; linarith)

-- The step lemma: a bound for ratios up to R gives a bound for ratios up to R+1.
/-- THE STEP LEMMA.  `Bound (drops b L) 20 R` on `[1, R]` gives, for `t >= 20` and `2 <= a <= r <= R + 1`,
a bound for `t * H(e^t)(e^(r t))`: first layer by the log form at level `sp <= 20 a - 7/5`, second layer
`(1 + 1e-8) c` times `layerBound` of the drops. -/
theorem step_le {b R t r a bu sp A1p A2p A1 A2 : ℝ} {L : List (ℝ × ℝ)}
    (hS : Bound (drops b L) 20 R) (hb : 0 ≤ b) (hL : ∀ q ∈ L, 1 ≤ q.1 ∧ 0 ≤ q.2) (hR : 1 ≤ R)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hrR : r ≤ R + 1)
    (hbu : Real.log 4 ≤ bu) (hbu1 : bu ≤ 14 / 10)
    (hthp : ∀ y : ℝ, Real.exp sp ≤ y → A1p * y ≤ θ y ∧ θ y ≤ A2p * y) (hsp : sp ≤ 20 * a - 7 / 5)
    (hthi : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ θ y ∧ θ y ≤ A2 * y) :
    t * roughSum (Real.exp t) (Real.exp (r * t)) ≤
      A2p * firstLayerLog bu a + (A2p - A1p) / (a - bu / 20) +
        (1 + 1 / 10 ^ 8) * (77077 / 100000) * layerBound A1 A2 r (1 + b) L := by
  have ht0 : 0 < t := by linarith
  have hr2 : 2 ≤ r := by linarith
  have hb4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb41 := log_four_lt
  have hz2 : 2 * t ≤ r * t := by nlinarith
  have hδ : 0 ≤ A2 - A1 := theta_gap_nonneg hthi
  have hδp : 0 ≤ A2p - A1p := theta_gap_nonneg hthp
  have hdec := roughSum_split (Real.exp t) (Real.exp (r * t)) (Real.exp_pos t).le (Real.exp_pos _).le
  have h1 := log_first_layer_le (t := t) (z := r * t) (A1p := A1p) (A2p := A2p) (by linarith) hz2
    (fun y hy => hthp y (le_trans (Real.exp_le_exp.2 (by nlinarith)) hy))
  have h1' := first_layer_log_le (t := t) (r := r) (a := a) (b := Real.log 4) (bu := bu) (A1p := A1p) (A2p := A2p)
    hb4 hbu hbu1 ht ha har (theta_upper_nonneg hthp) hδp
  set F2 := (Finset.Icc 2 ⌊Real.exp (r * t)⌋₊).filter
    (fun p : ℕ => p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp (r * t)) with hF2
  set P := primesIn (Real.exp t) (Real.exp (r * t / 2)) with hP
  have hexpz : Real.exp (r * t) = Real.exp (r * t / 2) * Real.exp (r * t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hterm : ∀ p ∈ F2, t * ((1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (Real.exp (r * t) / p)) ≤
      (1 + 1 / 10 ^ 8) * (77077 / 100000) *
        (t * (Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) * drops (1 + b) L (r * t / Real.log p - 1)) := by
    intro p hp
    simp only [hF2, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨_, hpp, hpt, hpz⟩ := hp
    have := inner_le hS (fun w w' _ hww => drops_anti b (fun q hq => (hL q hq).2) hww) hR ht
      (z := r * t) (by nlinarith) hpp hpt hpz
    rw [drops_one_add]
    linarith
  have hsub : F2 ⊆ P := by
    intro p hp
    simp only [hF2, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨_, hpp, hpt, hpz⟩ := hp
    have hpE : (p : ℝ) ≤ Real.exp (r * t / 2) := by
      by_contra hlt
      push Not at hlt
      nlinarith [Real.exp_pos (r * t / 2)]
    exact mem_pw_of (Real.exp_pos t).le hpp hpt hpE
  have hnn : ∀ p ∈ P, 0 ≤ Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ * drops (1 + b) L (r * t / Real.log p - 1) :=
    fun p _ => mul_nonneg (by positivity) (drops_nonneg (by linarith) (fun q hq => (hL q hq).2) _)
  have hsum : t * ∑ p ∈ F2, (1 / (p : ℝ)) * roughSum ((p : ℝ) - 1 / 2) (Real.exp (r * t) / p) ≤
      (1 + 1 / 10 ^ 8) * (77077 / 100000) * layerBound A1 A2 r (1 + b) L := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ p ∈ F2, (1 + 1 / 10 ^ 8) * (77077 / 100000) *
          (t * (Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) * drops (1 + b) L (r * t / Real.log p - 1)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ P, (1 + 1 / 10 ^ 8) * (77077 / 100000) *
          (t * (Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹) * drops (1 + b) L (r * t / Real.log p - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
          exact mul_nonneg (by norm_num) (by rw [mul_assoc]; exact mul_nonneg ht0.le (hnn p hp))
      _ = (1 + 1 / 10 ^ 8) * (77077 / 100000) * (t * ∑ p ∈ P,
          Real.log p * ((p : ℝ) * Real.log p ^ 2)⁻¹ * drops (1 + b) L (r * t / Real.log p - 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (layer_sum_le ht hr2 (by linarith) hL hδ hthi) (by norm_num)
  rw [hdec, mul_add]
  have h1t := mul_le_mul_of_nonneg_left h1 ht0.le
  linarith

-- A larger step function is still a bound.
theorem Bound.mono {f g : ℝ → ℝ} {T0 R : ℝ} (h : Bound f T0 R) (hfg : ∀ w, 1 ≤ w → w ≤ R → f w ≤ g w) :
    Bound g T0 R :=
  fun t w ht hw1 hw2 => (h t w ht hw1 hw2).trans (by have := hfg w hw1 hw2; nlinarith)

/-- With `ρ t = c / (log 4 * t)` the window statement `excessWith ρ (w t) t ≤ X` says `t * H / c - 1 ≤ X`. -/
theorem H_of_w2Dg {t z X : ℝ} (ht : 0 < t)
    (h : excessWith (fun t : ℝ => 77077 / 100000 / (Real.log 4 * t)) z t ≤ X) :
    t * roughSum (Real.exp t) (Real.exp z) ≤ 77077 / 100000 * (1 + X) := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold excessWith at h
  have e : roughSum (Real.exp t) (Real.exp z) / (Real.log 4 * (77077 / 100000 / (Real.log 4 * t))) =
      t * roughSum (Real.exp t) (Real.exp z) / (77077 / 100000) := by field_simp
  rw [e, sub_le_iff_le_add, div_le_iff₀ (by norm_num)] at h
  linarith

theorem hbr_const : WindowStep.ProductLow (fun t : ℝ => 77077 / 100000 / (Real.log 4 * t)) := by
  intro t ht
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have : 0 < t := by linarith
  exact le_of_eq (by field_simp)

-- The window bound for ratios from 1 to 2, in the form that the step lemma takes.
/-- THE `[1, 2]` RESULT in the new form: `t H(e^t)(e^(w t)) <= c (1 + f w)`, `f` = the node table of `lowRatioNodes`
below `1.805`, the value of `farValue` at `1.805` from there on. -/
theorem low_bound : Bound (fun w => if w < 361 / 200 then stepTail WindowStep.lowRatioNodes 0 0 w
    else (WindowStep.farValue (361 / 200) : ℝ)) 20 2 := by
  intro t w ht hw1 hw2
  have ht0 : 0 < t := by linarith
  beta_reduce
  by_cases hw : w < 361 / 200
  · rw [if_pos hw]
    refine H_of_w2Dg ht0 ?_
    have := (WindowStep.excess_le_step (ρ := fun t : ℝ => 77077 / 100000 / (Real.log 4 * t)) theta_lower_holds hbr_const
      theta_levels_hold 0 0 w hw1 hw).1 t ht
    exact this
  · rw [if_neg hw]
    refine H_of_w2Dg ht0 ?_
    have := WindowStep.far_bound (ρ := fun t : ℝ => 77077 / 100000 / (Real.log 4 * t)) theta_lower_holds hbr_const
      theta_levels_hold (a := 361 / 200) (by norm_num) ht (by push_cast; linarith) hw2
    exact this
end UpperWindow
end

section -- UpperWindowBound
-- The upper bound of the excess for ratios from 2 to 21/5.

/-!
# UpperWindowBound: `D <= 1105/10000` on `2 <= r <= 21/5`.
`step_le` applied three times to the step function `g = max (table below 2, M0)` with `M0 = 21/200`:
the checks are on cells of width `1/20` on `[2, 16/5]` against `M0` and of width `1/10` on `[16/5, 21/5]` against `1104/10000`.
-/

open Finset PrimeWindow Chebyshev

namespace UpperWindow

/-- Drops of `max (table, M0)`: at each node of the table the value falls to that of the next node
(the last node falls to `M0`). -/
def tableDrops (M0 : ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => []
  | [(b, v)] => [(b, max v M0 - M0)]
  | (b, v) :: (b', v') :: rest => (b, max v M0 - max v' M0) :: tableDrops M0 ((b', v') :: rest)

/-- The nodes are strictly increasing, starting above `a`. -/
def ascending : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, _) :: rest, a => decide (a < b) && ascending rest b

def castList (L : List (ℚ × ℚ)) : List (ℝ × ℝ) := L.map fun q => ((q.1 : ℝ), (q.2 : ℝ))

theorem drops_table_below {M0 : ℚ} : ∀ (rest : List (ℚ × ℚ)) (b v a : ℚ),
    ascending ((b, v) :: rest) a = true → ∀ w : ℝ, w < b →
      drops (M0 : ℝ) (castList (tableDrops M0 ((b, v) :: rest))) w = max v M0 := by
  intro rest
  induction rest with
  | nil =>
    intro b v a _ w hw
    simp only [tableDrops, castList, List.map_cons, List.map_nil, drops, if_pos hw]
    push_cast; ring
  | cons q rest ih =>
    obtain ⟨b', v'⟩ := q
    intro b v a h w hw
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hbb, h2⟩ := h
    have hb' : (b : ℝ) < b' := by exact_mod_cast hbb
    have := ih b' v' b (by simp only [ascending, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hbb, h2⟩)
      w (by linarith)
    simp only [tableDrops, castList, List.map_cons, drops] at this ⊢
    rw [if_pos hw, this]
    push_cast; ring

theorem table_le_drops {M0 : ℚ} : ∀ (nodes : List (ℚ × ℚ)) (a : ℚ), ascending nodes a = true → ∀ w : ℝ,
    (a : ℝ) ≤ w → w < WindowStep.lastNode nodes a →
      stepTailFrom nodes a 0 0 w ≤ drops (M0 : ℝ) (castList (tableDrops M0 nodes)) w := by
  intro nodes
  induction nodes with
  | nil => intro a _ w h1 h2; simp [WindowStep.lastNode] at h2; linarith
  | cons q rest ih =>
    obtain ⟨b, v⟩ := q
    intro a h w hw1 hw2
    simp only [stepTailFrom]
    by_cases hwb : w < b
    · rw [if_pos hwb]
      have := drops_table_below (M0 := M0) rest b v a h w hwb
      rw [this]
      push_cast; exact le_max_left _ _
    · rw [if_neg hwb]
      cases rest with
      | nil => simp [WindowStep.lastNode] at hw2; linarith
      | cons q' rest' =>
        obtain ⟨b', v'⟩ := q'
        simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
        have h' : ascending ((b', v') :: rest') b = true := by
          simp only [ascending, Bool.and_eq_true, decide_eq_true_eq]; exact h.2
        have := ih b h' w (not_lt.1 hwb) (by simpa [WindowStep.lastNode] using hw2)
        refine this.trans ?_
        simp only [tableDrops, castList, List.map_cons, drops, if_neg hwb, zero_add]
        exact le_refl _


/-- Upper bound, for `r` in the cell `[a, a2]`, of the piece of a drop at `v` (rational form). -/
def pieceCell (A2 δ a a2 v : ℚ) : ℚ :=
  if v + 1 < a2 then A2 * (v - 1) / a + δ * (v + 1) ^ 2 / (20 * a ^ 2) else A2 * (a2 - 2) / a2 + δ / 20

/-- Upper bound of `layerBound` on the cell `[a, a2]`. -/
def layerCell (A2 δ a a2 B : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => B * (A2 * (a2 - 2) / a2 + δ / 20)
  | (v, d) :: L => d * pieceCell A2 δ a a2 v + layerCell A2 δ a a2 B L

theorem piece_cell_ge {A2 δ a r a2 v : ℝ} (hA : 0 ≤ A2) (hδ : 0 ≤ δ) (ha : 2 ≤ a) (har : a ≤ r)
    (hra : r ≤ a2) (hv : a2 ≤ v + 1) :
    piece (A2 - δ) A2 r (min (v + 1) r) ≤ A2 * (a2 - 2) / a2 + δ / 20 := by
  have hr0 : 0 < r := by linarith
  have ha20 : 0 < a2 := by linarith
  rw [min_eq_right (by linarith)]
  unfold piece
  have e1 : A2 * (r - 2) / r = A2 - 2 * A2 / r := by field_simp
  have e2 : A2 * (a2 - 2) / a2 = A2 - 2 * A2 / a2 := by field_simp
  have e3 : (A2 - (A2 - δ)) * r ^ 2 / (20 * r ^ 2) = δ / 20 := by field_simp; ring
  have h4 : 2 * A2 / a2 ≤ 2 * A2 / r := div_le_div_of_nonneg_left (by positivity) hr0 hra
  rw [e1, e2, e3]; linarith

theorem piece_cell_lt {A2 δ a r a2 v : ℝ} (hA : 0 ≤ A2) (hδ : 0 ≤ δ) (ha : 2 ≤ a) (har : a ≤ r)
    (hv1 : 1 ≤ v) (hv : v + 1 < a2) :
    piece (A2 - δ) A2 r (min (v + 1) r) ≤ A2 * (v - 1) / a + δ * (v + 1) ^ 2 / (20 * a ^ 2) := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  unfold piece
  rcases le_total r (v + 1) with h | h
  · rw [min_eq_right h]
    have e1 : A2 * (r - 2) / r = A2 - 2 * A2 / r := by field_simp
    have e3 : (A2 - (A2 - δ)) * r ^ 2 / (20 * r ^ 2) = δ / 20 := by field_simp; ring
    have h4 : 2 * A2 / (v + 1) ≤ 2 * A2 / r := div_le_div_of_nonneg_left (by positivity) hr0 h
    have h5 : A2 - 2 * A2 / (v + 1) = A2 * (v - 1) / (v + 1) := by field_simp; ring
    have h6 : A2 * (v - 1) / (v + 1) ≤ A2 * (v - 1) / a :=
      div_le_div_of_nonneg_left (by nlinarith) ha0 (by linarith)
    have h7 : δ / 20 ≤ δ * (v + 1) ^ 2 / (20 * a ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : a ^ 2 ≤ (v + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hδ]
    rw [e1, e3]; linarith
  · rw [min_eq_left h]
    have h1 : A2 * (v + 1 - 2) / r ≤ A2 * (v - 1) / a := by
      rw [show v + 1 - 2 = v - 1 by ring]
      exact div_le_div_of_nonneg_left (by nlinarith) ha0 har
    have h2 : (A2 - (A2 - δ)) * (v + 1) ^ 2 / (20 * r ^ 2) ≤ δ * (v + 1) ^ 2 / (20 * a ^ 2) := by
      rw [show A2 - (A2 - δ) = δ by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith


theorem layer_le_cell {A1 A2 : ℝ} {A2q δq a a2 B : ℚ} (hA2 : A2 = A2q) (hA1 : A1 = A2q - δq)
    (hA : 0 ≤ A2q) (hδ : 0 ≤ δq) (ha : 2 ≤ (a : ℝ)) {r : ℝ} (har : (a : ℝ) ≤ r) (hra : r ≤ a2)
    (hB : 0 ≤ B) : ∀ L : List (ℚ × ℚ), (∀ q ∈ L, 1 ≤ q.1 ∧ 0 ≤ q.2) →
      layerBound A1 A2 r B (castList L) ≤ (layerCell A2q δq a a2 B L : ℝ) := by
  have hA' : (0 : ℝ) ≤ A2q := by exact_mod_cast hA
  have hδ' : (0 : ℝ) ≤ δq := by exact_mod_cast hδ
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  intro L
  induction L with
  | nil =>
    intro _
    have h := piece_cell_ge (A2 := (A2q : ℝ)) (δ := δq) (a := a) (r := r) (a2 := a2) (v := (a2 : ℝ) - 1)
      hA' hδ' ha har hra (by linarith)
    rw [sub_add_cancel, min_eq_right hra] at h
    simp only [layerBound, layerCell, castList, List.map_nil, piece]
    subst hA2 hA1
    push_cast
    exact mul_le_mul_of_nonneg_left h hB'
  | cons q L ih =>
    obtain ⟨v, d⟩ := q
    intro hL
    obtain ⟨hv, hd⟩ := hL (v, d) (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [layerBound, layerCell, castList, List.map_cons] at ih' ⊢
    push_cast
    refine add_le_add ?_ ih'
    subst hA2 hA1
    refine mul_le_mul_of_nonneg_left ?_ hd'
    by_cases h : v + 1 < a2
    · have h' : (v : ℝ) + 1 < a2 := by exact_mod_cast h
      have := piece_cell_lt (A2 := (A2q : ℝ)) (δ := δq) (a := a) (r := r) hA' hδ' ha har hv' h'
      simp only [pieceCell, if_pos h]
      push_cast
      exact this
    · have h' : (a2 : ℝ) ≤ v + 1 := by exact_mod_cast not_lt.1 h
      have := piece_cell_ge (A2 := (A2q : ℝ)) (δ := δq) (a := a) (r := r) (a2 := a2) (v := v)
        hA' hδ' ha har hra h'
      simp only [pieceCell, if_neg h]
      push_cast
      exact this


/-- The largest `v` of the list, and the sums of `d (v - 1)` and `d (v + 1)^2`. -/
def vmax : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (v, _) :: L => max v (vmax L)

def sumS1 : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (v, d) :: L => d * (v - 1) + sumS1 L

def sumS2 : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (v, d) :: L => d * (v + 1) ^ 2 + sumS2 L

/-- `layerCell`; as a closed form in sums over the nodes (quick for the kernel);
the second branch splits off the drops of the nodes with `v + 1 >= a2`. -/
def layBound (A2 δ a a2 B : ℚ) (L : List (ℚ × ℚ)) : ℚ :=
  if vmax L + 1 < a2 then
    B * (A2 * (a2 - 2) / a2 + δ / 20) + A2 * sumS1 L / a + δ * sumS2 L / (20 * a ^ 2)
  else (B + ((L.filter fun q => !decide (q.1 + 1 < a2)).map Prod.snd).sum) * (A2 * (a2 - 2) / a2 + δ / 20) +
    A2 * sumS1 (L.filter fun q => q.1 + 1 < a2) / a + δ * sumS2 (L.filter fun q => q.1 + 1 < a2) / (20 * a ^ 2)

theorem le_vmax {q : ℚ × ℚ} : ∀ {L : List (ℚ × ℚ)}, q ∈ L → q.1 ≤ vmax L := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons p L ih =>
    intro h
    obtain ⟨v, d⟩ := p
    simp only [vmax]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem layBound_eq (A2 δ a a2 B : ℚ) (L : List (ℚ × ℚ)) :
    layBound A2 δ a a2 B L = layerCell A2 δ a a2 B L := by
  unfold layBound
  split_ifs with h
  · have : ∀ L : List (ℚ × ℚ), (∀ q ∈ L, q.1 + 1 < a2) → layerCell A2 δ a a2 B L =
        B * (A2 * (a2 - 2) / a2 + δ / 20) + A2 * sumS1 L / a + δ * sumS2 L / (20 * a ^ 2) := by
      intro L
      induction L with
      | nil => intro _; simp [layerCell, sumS1, sumS2]
      | cons p L ih =>
        obtain ⟨v, d⟩ := p
        intro hL
        have h1 := hL (v, d) (by simp)
        simp only [layerCell, sumS1, sumS2, pieceCell, if_pos h1]
        rw [ih (fun q hq => hL q (by simp [hq]))]
        ring
    exact (this L (fun q hq => lt_of_le_of_lt (by linarith [le_vmax hq]) h)).symm
  · clear h
    induction L with
    | nil => simp [layerCell, sumS1, sumS2]
    | cons p L ih =>
      obtain ⟨v, d⟩ := p
      simp only [layerCell, pieceCell, ← ih]
      by_cases h : v + 1 < a2 <;> simp [h, sumS1, sumS2] <;> ring

/-- First-layer bound at the left end `a` of a cell (theta between `.989661 y` and `1.010611 y` from `e^20` on, log form). -/
def firstLayer (a : ℚ) : ℚ :=
  (1 + WindowStep.thetaErr) * WindowStep.firstLayerQ a + (2095 / 100000) / (a - WindowStep.logFourUp / 20)

/-- The bound of `D` on the cell `[a, a2]` that `step_le` gives for the drops `L` with base `M0`. -/
def cellValue (M0 : ℚ) (L : List (ℚ × ℚ)) (a a2 : ℚ) : ℚ :=
  (firstLayer a + (1 + 1 / 10 ^ 8) * WindowStep.productConst *
    layBound (1 + WindowStep.thetaErr) (2095 / 100000) a a2 (1 + M0) L) / WindowStep.productConst - 1

def cellOK (M0 thr : ℚ) (L : List (ℚ × ℚ)) (a a2 : ℚ) : Bool :=
  decide (2 ≤ a) && decide (cellValue M0 L a a2 ≤ thr)

theorem cell_bound {M0 thr : ℚ} {L : List (ℚ × ℚ)} {a a2 : ℚ} (hok : cellOK M0 thr L a a2 = true)
    (hM0 : 0 ≤ M0) (hL : ∀ q ∈ L, 1 ≤ q.1 ∧ 0 ≤ q.2) {R : ℝ}
    (hS : Bound (drops (M0 : ℝ) (castList L)) 20 R) (hR : 1 ≤ R) {t r : ℝ} (ht : 20 ≤ t)
    (har : (a : ℝ) ≤ r) (hra : r ≤ a2) (hrR : r ≤ R + 1) :
    t * roughSum (Real.exp t) (Real.exp (r * t)) ≤ 77077 / 100000 * (1 + (thr : ℝ)) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨ha2, hval⟩ := hok
  obtain ⟨hbl, hbh⟩ := WindowStep.log4_bounds
  have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hL' : ∀ q ∈ castList L, 1 ≤ q.1 ∧ 0 ≤ q.2 := by
    intro q hq
    simp only [castList, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hL q' hq'
    exact ⟨by show (1 : ℝ) ≤ (q'.1 : ℝ); exact_mod_cast h1, by show (0 : ℝ) ≤ (q'.2 : ℝ); exact_mod_cast h2⟩
  have hth : ∀ y : ℝ, Real.exp 20 ≤ y →
      (989661 / 1000000) * y ≤ θ y ∧ θ y ≤ (1 + (WindowStep.thetaErr : ℝ)) * y :=
    fun y hy => ⟨WindowStep.theta_lower theta_lower_holds (s := 20) (by norm_num) hy, theta_levels_hold y hy⟩
  have hmain := step_le (b := (M0 : ℝ)) (R := R) (t := t) (r := r) (a := a) (bu := (WindowStep.logFourUp : ℝ))
    (sp := 20) (A1p := 989661 / 1000000) (A2p := 1 + (WindowStep.thetaErr : ℝ))
    (A1 := 989661 / 1000000) (A2 := 1 + (WindowStep.thetaErr : ℝ)) hS (by exact_mod_cast hM0) hL' hR ht ha2' har hrR
    (by simp only [WindowStep.logFourUp]; push_cast; linarith) (by simp only [WindowStep.logFourUp]; push_cast; norm_num)
    hth (by linarith) hth
  have hlay := layer_le_cell (A1 := 989661 / 1000000) (A2 := 1 + (WindowStep.thetaErr : ℝ))
    (A2q := 1 + WindowStep.thetaErr) (δq := 2095 / 100000) (a := a) (a2 := a2) (B := 1 + M0)
    (by push_cast; rfl) (by simp only [WindowStep.thetaErr]; push_cast; norm_num)
    (by simp only [WindowStep.thetaErr]; norm_num) (by norm_num) ha2' har hra (by linarith) L hL
  have hq : firstLayer a + (1 + 1 / 10 ^ 8) * WindowStep.productConst *
      layerCell (1 + WindowStep.thetaErr) (2095 / 100000) a a2 (1 + M0) L ≤ WindowStep.productConst * (1 + thr) := by
    unfold cellValue at hval
    rw [layBound_eq] at hval
    have hc : (0 : ℚ) < WindowStep.productConst := by simp only [WindowStep.productConst]; norm_num
    rw [sub_le_iff_le_add, div_le_iff₀ hc] at hval
    linarith
  have hqR := (Rat.cast_le (K := ℝ)).2 hq
  have hfirst : (1 + (WindowStep.thetaErr : ℝ)) * firstLayerLog (WindowStep.logFourUp : ℝ) a +
      ((1 + (WindowStep.thetaErr : ℝ)) - 989661 / 1000000) / (a - (WindowStep.logFourUp : ℝ) / 20) =
      (firstLayer a : ℝ) := by
    simp only [firstLayer, WindowStep.firstLayerQ, firstLayerLog, WindowStep.thetaErr]
    push_cast
    ring
  have hc0 : (0 : ℝ) ≤ (1 + 1 / 10 ^ 8) * (77077 / 100000) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hlay hc0
  simp only [WindowStep.productConst] at hqR
  push_cast at hfirst hqR hlay hmul
  linarith


/-- The cells `[a0 + j w, a0 + (j + 1) w]`, `j < n`, all pass `cellOK`. -/
def cellsOK (M0 thr : ℚ) (L : List (ℚ × ℚ)) (a0 w : ℚ) : ℕ → Bool
  | 0 => true
  | n + 1 => cellOK M0 thr L (a0 + n * w) (a0 + (n + 1) * w) && cellsOK M0 thr L a0 w n

/-- Every `r` in `[lo, hi]` lies in a cell that passes `cellOK`. -/
def Covers (M0 thr : ℚ) (L : List (ℚ × ℚ)) (lo hi : ℚ) : Prop :=
  ∀ r : ℝ, (lo : ℝ) ≤ r → r ≤ hi → ∃ a a2 : ℚ, cellOK M0 thr L a a2 = true ∧ (a : ℝ) ≤ r ∧ r ≤ a2

theorem cells_covers (M0 thr : ℚ) (L : List (ℚ × ℚ)) (a0 w : ℚ) : ∀ n : ℕ,
    cellsOK M0 thr L a0 w (n + 1) = true → Covers M0 thr L a0 (a0 + ((n : ℚ) + 1) * w) := by
  intro n
  induction n with
  | zero =>
    intro h r h1 h2
    simp only [cellsOK, Bool.and_true] at h
    refine ⟨_, _, h, ?_, ?_⟩ <;> simp at h1 h2 ⊢ <;> assumption
  | succ n ih =>
    intro h r h1 h2
    have h : (cellOK M0 thr L (a0 + ((n + 1 : ℕ) : ℚ) * w) (a0 + (((n + 1 : ℕ) : ℚ) + 1) * w) &&
        cellsOK M0 thr L a0 w (n + 1)) = true := h
    rw [Bool.and_eq_true] at h
    by_cases hr : r ≤ ((a0 + ((n : ℚ) + 1) * w : ℚ) : ℝ)
    · exact ih h.2 r h1 hr
    · refine ⟨_, _, h.1, ?_, h2⟩
      have := (not_le.1 hr).le
      push_cast at this ⊢
      exact this

theorem Covers.join {M0 thr : ℚ} {L : List (ℚ × ℚ)} {lo mid hi : ℚ} (h1 : Covers M0 thr L lo mid)
    (h2 : Covers M0 thr L mid hi) : Covers M0 thr L lo hi := by
  intro r hlo hhi
  by_cases hr : r ≤ mid
  · exact h1 r hlo hr
  · exact h2 r (not_le.1 hr).le hhi

theorem le_drops {b : ℝ} {L : List (ℝ × ℝ)} (hL : ∀ q ∈ L, 0 ≤ q.2) (w : ℝ) : b ≤ drops b L w := by
  induction L with
  | nil => exact le_rfl
  | cons q L ih =>
    obtain ⟨v, d⟩ := q
    have := ih (fun q hq => hL q (by simp [hq]))
    have hd : 0 ≤ d := hL (v, d) (by simp)
    simp only [drops]
    split_ifs <;> linarith

/-- One more step: if the cells cover `[2, hi]` and `R' <= hi`, `R' <= R + 1`, then `Bound g 20 R` gives `Bound g 20 R'`. -/
theorem extend_bound {M0 : ℚ} {L : List (ℚ × ℚ)} (hM0 : 0 ≤ M0) (hL : ∀ q ∈ L, 1 ≤ q.1 ∧ 0 ≤ q.2)
    {R R' : ℝ} (hS : Bound (drops (M0 : ℝ) (castList L)) 20 R) (hR2 : 2 ≤ R) {hi : ℚ}
    (hc : Covers M0 M0 L 2 hi) (hR' : R' ≤ hi) (hRR' : R' ≤ R + 1) :
    Bound (drops (M0 : ℝ) (castList L)) 20 R' := by
  intro t w ht hw1 hw2
  by_cases hw : w ≤ R
  · exact hS t w ht hw1 hw
  · push Not at hw
    obtain ⟨a, a2, hk, h1, h2⟩ := hc w (by push_cast; linarith) (hw2.trans hR')
    have := cell_bound hk hM0 hL hS (by linarith) ht h1 h2 (by linarith)
    have hL' : ∀ q ∈ castList L, 0 ≤ q.2 := by
      intro q hq
      simp only [castList, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      show (0 : ℝ) ≤ (q'.2 : ℝ); exact_mod_cast (hL q' hq').2
    have h3 := le_drops (b := (M0 : ℝ)) hL' w
    refine this.trans ?_
    nlinarith

/-- The recursion constant: `D <= 263/2500` for `2 <= r <= 16/5`; the table below `2` is `max (table, this)`. -/
def settleLevel : ℚ := 263 / 2500

/-- The drops of `max (table of lowRatioNodes, settleLevel)`, made from the node table by a rule. -/
def tableL : List (ℚ × ℚ) := tableDrops settleLevel WindowStep.lowRatioNodes


def rowLow : cellsOK settleLevel settleLevel tableL 2 (1 / 20) 24 = true := by decide +kernel
def rowHigh : cellsOK settleLevel (1104 / 10000) tableL (16 / 5) (1 / 10) 10 = true := by decide +kernel

def tableL_ascending : ascending WindowStep.lowRatioNodes 1 = true := by decide +kernel
def tableL_lastB : WindowStep.lastNode WindowStep.lowRatioNodes 1 = 361 / 200 := by decide +kernel
def tableL_nonneg : ∀ q ∈ tableL, 1 ≤ q.1 ∧ 0 ≤ q.2 := by decide +kernel

theorem farVal_le_settle : (WindowStep.farValue (361 / 200) : ℝ) ≤ settleLevel := by
  have : WindowStep.farValue (361 / 200) ≤ settleLevel := by
    norm_num [WindowStep.farValue, WindowStep.logFourUp, WindowStep.thetaErr, WindowStep.productConst, settleLevel]
  exact_mod_cast this

theorem tableL_castList_nonneg : ∀ q ∈ castList tableL, 0 ≤ q.2 := by
  intro q hq
  simp only [castList, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  show (0 : ℝ) ≤ (q'.2 : ℝ); exact_mod_cast (tableL_nonneg q' hq').2

/-- The recursion starts: the table below `2` is below `drops settleLevel tableL`. -/
theorem bound_two : Bound (drops (settleLevel : ℝ) (castList tableL)) 20 2 := by
  refine low_bound.mono fun w hw1 hw2 => ?_
  beta_reduce
  split_ifs with h
  · have hl : (WindowStep.lastNode WindowStep.lowRatioNodes 1 : ℝ) = 361 / 200 := by rw [tableL_lastB]; norm_num
    exact table_le_drops (M0 := settleLevel) WindowStep.lowRatioNodes 1 tableL_ascending w (by simpa using hw1)
      (by rw [hl]; exact h)
  · exact farVal_le_settle.trans (le_drops tableL_castList_nonneg w)

theorem covers_of {M0 thr : ℚ} {L : List (ℚ × ℚ)} {a0 w hi : ℚ} {n : ℕ}
    (h : cellsOK M0 thr L a0 w (n + 1) = true) (e : a0 + ((n : ℚ) + 1) * w = hi) :
    Covers M0 thr L a0 hi := e ▸ cells_covers M0 thr L a0 w n h

theorem covers_low : Covers settleLevel settleLevel tableL 2 (16 / 5) :=
  covers_of (n := 23) rowLow (by norm_num)

theorem covers_high : Covers settleLevel (1104 / 10000) tableL (16 / 5) (21 / 5) :=
  covers_of (n := 9) rowHigh (by norm_num)

theorem bound_three : Bound (drops (settleLevel : ℝ) (castList tableL)) 20 3 :=
  extend_bound (by norm_num [settleLevel]) tableL_nonneg bound_two le_rfl covers_low
    (by norm_num) (by norm_num)

theorem bound_high : Bound (drops (settleLevel : ℝ) (castList tableL)) 20 (16 / 5) :=
  extend_bound (by norm_num [settleLevel]) tableL_nonneg bound_three (by norm_num) covers_low
    (by norm_num) (by norm_num)

/-- `t H / c <= 1 + X` gives `D <= X` (the Mertens bound `mertensProduct_lower`). -/
theorem w2D_of_H {t z X : ℝ} (ht : 20 ≤ t)
    (h : t * roughSum (Real.exp t) (Real.exp z) ≤ 77077 / 100000 * (1 + X)) : excessExp z t ≤ X := by
  have hb := LibraryBridge.mertensProduct_lower t ht
  have t0 : 0 < t := by linarith
  have hH : 0 ≤ roughSum (Real.exp t) (Real.exp z) := Finset.sum_nonneg fun m _ => by positivity
  have h1 : roughSum (Real.exp t) (Real.exp z) / (Real.log 4 * mertensProduct t) ≤
      roughSum (Real.exp t) (Real.exp z) / (77077 / 100000 / t) :=
    div_le_div_of_nonneg_left hH (by positivity) hb
  have e : roughSum (Real.exp t) (Real.exp z) / (77077 / 100000 / t) =
      t * roughSum (Real.exp t) (Real.exp z) / (77077 / 100000) := by field_simp
  rw [e] at h1
  have h2 : t * roughSum (Real.exp t) (Real.exp z) / (77077 / 100000) ≤ 1 + X := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  unfold excessExp
  linarith

theorem upper_key : ∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 2 ≤ r → r ≤ 21 / 5 → excessExp (r * t) t ≤ 1104 / 10000 := by
  intro t ht r h2 h5
  refine w2D_of_H ht ?_
  have hM0 : (0 : ℚ) ≤ settleLevel := by norm_num [settleLevel]
  by_cases hr : r ≤ 16 / 5
  · obtain ⟨a, a2, hk, h1, h3⟩ := covers_low r (by push_cast; linarith) (by push_cast; linarith)
    have := cell_bound hk hM0 tableL_nonneg bound_high (by norm_num) ht h1 h3 (by linarith)
    refine this.trans ?_
    norm_num [settleLevel]
  · obtain ⟨a, a2, hk, h1, h3⟩ := covers_high r (by push_cast; linarith) (by push_cast; linarith)
    have := cell_bound hk hM0 tableL_nonneg bound_high (by norm_num) ht h1 h3 (by linarith)
    refine this.trans ?_
    norm_num

-- The upper window bound 1105/10000 for ratios from 2 to 21/5.
/-- THE UPPER WINDOWS: `D <= 1105/10000` for `t >= 20` and `2 <= r <= 21/5`; at `t = 20` with the margin
`3/100 e^(-20 (r-1))` that `close_with_windows` asks for. -/
theorem upper_window_bound :
    (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 2 ≤ r → r ≤ 21 / 5 → excessExp (r * t) t ≤ 1105 / 10000) ∧
    (∀ r : ℝ, 2 ≤ r → r ≤ 21 / 5 →
      excessExp (r * 20) 20 ≤ 1105 / 10000 - 3 / 100 * Real.exp (-(20 * (r - 1)))) := by
  refine ⟨fun t ht r h2 h5 => (upper_key t ht r h2 h5).trans (by norm_num), fun r h2 h5 => ?_⟩
  have hk := upper_key 20 le_rfl r h2 h5
  have e1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (1 : ℝ)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e2 : Real.exp (-(20 * (r - 1))) ≤ (1 / 2) ^ 20 := by
    have : Real.exp (-(20 * (r - 1))) ≤ Real.exp (-1) ^ 20 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    exact this.trans (pow_le_pow_left₀ (Real.exp_pos _).le e1 20)
  have : (3 : ℝ) / 100 * Real.exp (-(20 * (r - 1))) ≤ 3 / 100 * (1 / 2) ^ 20 :=
    mul_le_mul_of_nonneg_left e2 (by norm_num)
  have : (3 : ℝ) / 100 * (1 / 2) ^ 20 ≤ 1 / 10000 := by norm_num
  linarith

end UpperWindow
end

section -- LargeRangeClose
-- The closing step for n from two to the power 96 on, from the facts that the scans and the windows give.

/-!
The closing step for `n ≥ 2^96`. `large_sum_le_one` takes only the four facts about the table that the scan files prove; the
windows come from `nearStep`, `upper_window_bound` and `low_window`, the tail from `large_ratio_tail`.
-/

open TableClosing

namespace LargeRange

/-- Above `2^96` the primes in `(n/8, n/2]` alone give the free points the weight `1.34 / log n`. -/
theorem free_sum_above_two_pow_96 (n : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A) (hn : 2 ^ 96 ≤ n) :
    ((134 : ℝ) / 100) / Real.log n ≤ ∑ m ∈ freePoints n 420 A, (1 : ℝ) / m :=
  free_sum_ge n 420 A h1 primes_of_420_le_seven (by omega) _ (prime_reciprocal_sum_window_large n hn)

theorem hnum_aux (δ N : ℝ) (hN : N = (2 : ℝ) ^ 96) (hδ : 1 / 10 ^ 6 < δ) :
    (3640 : ℝ) * Real.log N < δ * (134 / 100) * N := by
  have hlogN : Real.log N = 96 * Real.log 2 := by rw [hN, Real.log_pow]; norm_num
  have hbig : (10 : ℝ) ^ 28 ≤ N := by rw [hN]; norm_num
  have hl := Real.log_two_lt_d9
  have hp : (0 : ℝ) < N := by linarith [(by positivity : (0:ℝ) < 10 ^ 28)]
  have h1 : (1 / 10 ^ 6 : ℝ) * N < δ * N := mul_lt_mul_of_pos_right hδ hp
  rw [hlogN]
  nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem one_mem_le (n : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1 : 1 ∈ A) : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have hsub : A ⊆ {1} := by
    intro b hb
    by_contra hne
    have hne' : b ≠ 1 := by simpa using hne
    have := hA2 1 h1 b hb (Ne.symm hne')
    rw [Nat.lcm_one_left] at this
    exact absurd (hA1 b hb).2 (not_le.2 this)
  calc ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℚ) / a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = 1 := by simp

theorem hN_facts (N : ℝ) (hN : N = (2 : ℝ) ^ 96) : (8 : ℝ) < N ∧ (3 : ℝ) ≤ N := by
  have : (10 : ℝ) ^ 28 ≤ N := by rw [hN]; norm_num
  constructor <;> nlinarith [this]

theorem log8_div (N : ℝ) (hN : N = (2 : ℝ) ^ 96) : Real.log 8 / Real.log N = 1 / 32 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h96 : Real.log N = 96 * Real.log 2 := by rw [hN, Real.log_pow]; norm_num
  rw [h8, h96]
  field_simp
  norm_num

theorem hstart_aux (n : ℕ) (N U : ℝ) (hN : N = (2 : ℝ) ^ 96) (hnN : N ≤ n)
    (hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U) :
    1 + (91 / 25 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77077 / 100000) * (1 - 65 / 100)) := by
  obtain ⟨h8, _⟩ := hN_facts N hN
  refine close_start_bound n N U (134 / 100) _ _ _ h8 hnN hUlow (by norm_num) (by norm_num) (by norm_num) ?_
  rw [log8_div N hN]
  norm_num

theorem hdelta_aux (eps : ℚ) (heR : (eps : ℝ) ≤ 2825 / 10 ^ 7) :
    (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100)) := by
  have : 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100)) ≤
      20 * (2825 / 10 ^ 7) / ((77077 / 100000) * (1 - 65 / 100)) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  push_cast
  norm_num at this ⊢
  linarith

theorem hKU_aux (n : ℕ) (eps : ℚ) (N U : ℝ) (hN : N = (2 : ℝ) ^ 96) (hnN : N ≤ n)
    (hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U)
    (hδ : (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100))) :
    ((3640 : ℚ) : ℝ) / n < (((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100))) * U := by
  obtain ⟨_, h3⟩ := hN_facts N hN
  refine close_error_bound n (22 / 1000) eps 3640 N U (134 / 100) 20 (77077 / 100000) (65 / 100) h3 hnN
    (by norm_num) (by linarith) hUlow ?_
  have h := hnum_aux _ _ hN hδ
  rw [show ((3640 : ℚ) : ℝ) = 3640 by norm_num]
  exact h

theorem big_close
    (hSmall : SmallTableCheck)
    (hcov : ∀ d : ℕ, d ∣ 420 → d ≠ 1 → ∀ t : ℕ, 6 ≤ t → 1 ≤ coverSum 6 420 tableWeight d t)
    (n : ℕ) (hn : 2 ^ 96 ≤ n) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1A : 1 ∉ A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  obtain ⟨ft, hfA, hf0, hfB, hint, hIt, hTail⟩ := large_ratio_tail
  have hD : ∀ t : ℝ, 20 < t → ∀ r : ℝ, 1 ≤ r → excessExp (r * t) t ≤ WindowBudget.joinedStep ft r := by
    intro t ht r hr
    unfold WindowBudget.joinedStep
    split_ifs with h5
    · rcases lt_or_ge r 2 with h2 | h2
      · exact (WindowBudget.mid_window r hr h2).1 t ht.le
      · exact (UpperWindow.upper_window_bound.1 t ht.le r h2 h5).trans (WindowBudget.nearStep_spec r r le_rfl).2.2
    · exact hTail.1 t ht r (not_le.1 h5)
  have hD0 : ∀ r : ℝ, 1 ≤ r → excessExp (r * 20) 20 ≤ WindowBudget.joinedStep ft r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
    intro r hr
    unfold WindowBudget.joinedStep
    split_ifs with h5
    · rcases lt_or_ge r 2 with h2 | h2
      · exact (WindowBudget.mid_window r hr h2).2
      · exact (UpperWindow.upper_window_bound.2 r h2 h5).trans
          (sub_le_sub_right (WindowBudget.nearStep_spec r r le_rfl).2.2 _)
    · exact hTail.2.1 r (not_le.1 h5)
  have hD2 : ∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → -(91 / 25 : ℝ) * WindowBudget.joinedStep ft r ≤ excessExp (r * t + Real.log 4) t := by
    intro t ht r hr
    unfold WindowBudget.joinedStep
    split_ifs with h5
    · linarith [low_window ht hr h5, (WindowBudget.nearStep_spec r r le_rfl).2.2]
    · exact hTail.2.2 t ht r (not_le.1 h5)
  have hn7 : 10 ^ 7 ≤ n := le_trans (by norm_num) hn
  obtain ⟨eps, he1, he2, hF2, h3e⟩ := first_sum_excess hSmall n hn7
  have hnpos : (0 : ℚ) < n := by
    have : 0 < n := lt_of_lt_of_le (by norm_num) hn7
    exact_mod_cast this
  have hnR : (2 : ℝ) ^ 96 ≤ n := by exact_mod_cast hn
  have heR : (eps : ℝ) ≤ 2825 / 10 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).2 he2
    simpa using this
  have heL : (2824 / 10 ^ 7 : ℝ) ≤ eps := by
    have := (Rat.cast_le (K := ℝ)).2 he1
    simpa using this
  have he0 : (0 : ℚ) ≤ eps := le_trans (by norm_num) he1
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = ∑ m ∈ freePoints n 420 A, (1 : ℝ) / m := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 : ℝ) ^ 96 := ⟨_, rfl⟩
  have hnN : N ≤ n := by rw [hN]; exact hnR
  have hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U := by
    rw [hUdef]; exact free_sum_above_two_pow_96 n A h1A hn
  have hstart : 1 + (91 / 25 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77077 / 100000) * (1 - 65 / 100)) :=
    hstart_aux n N U hN hnN hUlow
  have hδ : (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100)) :=
    hdelta_aux eps heR
  have hKU : ((3640 : ℚ) : ℝ) / n < (((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77077 / 100000) * (1 - 65 / 100))) * U :=
    hKU_aux n eps N U hN hnN hUlow hδ
  have hE := WindowStep.exp20_ge
  have hKk : ((3640 : ℚ) : ℝ) ≤ (3 / 100) * (eps : ℝ) * Real.exp 20 := by
    have : (2824 / 10 ^ 7 : ℝ) * 485000000 ≤ eps * Real.exp 20 :=
      mul_le_mul heL hE (by norm_num) (le_trans (by norm_num) heL)
    push_cast; linarith
  refine close_with_windows 6 420 n (by norm_num) tableWeight tableWeight_nonneg (22 / 1000) eps 3640 he0 A hA1 hA2 h1A ?_ (table_window_excess n)
    ?_ ?_ (by norm_num) (by norm_num) 20 ?_ (by linarith) (77077 / 100000) (65 / 100) (91 / 25) (3 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (WindowBudget.joinedStep ft)
    ((WindowBudget.joinedStep_anti ft hfA hfB).antitoneOn _) (fun x _ => WindowBudget.joinedStep_nonneg ft hf0 x)
    ((if_pos (by norm_num)).trans_le (WindowBudget.nearStep_spec 1 1 le_rfl).2.1)
    (fun N r hr hr0 => (WindowBudget.joinedStep_sum_le ft hfA hf0 hfB hint _ hIt N r hr hr0).trans (by norm_num))
    hD hD0 hD2 LibraryBridge.mertensProduct_lower U hUdef hstart hKk hKU
  · intro a ha
    obtain ⟨ha1, han⟩ := hA1 a ha
    have hge : 6 ≤ 6 * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left 6 han
    by_cases hg : Nat.gcd a 420 = 1
    · rw [hg]
      by_cases ht : 40300000 ≤ 6 * n / a
      · exact first_sum_ge_one _ ht
      · exact hSmall _ hge (by omega)
    · exact hcov _ (Nat.gcd_dvd_right _ _) hg _ hge
  · intro a hcop han
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; norm_num [Nat.Coprime] at hcop
      · exact h
    exact h3e a ha1 han
  · have : (1872 : ℚ) / n ≤ 3640 / n := div_le_div_of_nonneg_right (by norm_num) hnpos.le
    linarith
  · intro p hp hd
    have h7 : (p : ℝ) ≤ 7 := by exact_mod_cast primes_of_420_le_seven p hp hd
    linarith

-- From two to the power 96 on the sum of reciprocals is at most 1, given the scan facts.
theorem large_sum_le_one
    (hSmall : SmallTableCheck)
    (hcov : ∀ d : ℕ, d ∣ 420 → d ≠ 1 → ∀ t : ℕ, 6 ≤ t → 1 ≤ coverSum 6 420 tableWeight d t)
    (n : ℕ) (hn : 2 ^ 96 ≤ n) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  by_cases h1 : 1 ∈ A
  · exact one_mem_le n A hA1 hA2 h1
  · have := big_close hSmall hcov n hn A hA1 hA2 h1
    have h' : ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by push_cast; exact this
    exact (Rat.cast_lt.1 h').le

end LargeRange
end

section -- LargeRangeClaim
-- The claim for every n above two to the power 96.

/-!
`claim` for every `n > 2^96`, with no hypothesis left.

The closing theorem `LargeRange.large_sum_le_one` asks for two facts, each proved in another file:
`F_1 ≥ 1` up to 40,300,000 (`small_join_all`) and `F_d ≥ 1` for the divisors `d > 1` of 420 (`ExactScan.divisors_covered`).

Only `claim_above_two_pow_96` is used by another file (`R5FinalGlue`).
-/

-- The claim for every n above two to the power 96.
/-- The statement of `claim` for every `n > 2^96`. -/
theorem claim_above_two_pow_96 :
    ∀ (n : ℕ) (A : Finset ℕ), 2 ^ 96 < n → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  fun n A hn hA1 hA2 hs => absurd hs <| not_lt.2 <|
    LargeRange.large_sum_le_one small_join_all ExactScan.divisors_covered n hn.le A hA1 hA2
end

section -- R5FinalGlue
-- The claim for every n: it joins the small range, the middle range and the range above two to the power 96.

/-!
The claim for every `n`, with no hypothesis left. It joins the three ranges of `n`:
`n ≤ 297` by the greedy cover (`SmallRange.claim_small`), `298 ≤ n ≤ 2^96` with table 4b
(`mid_range_claim`), and `n > 2^96` by windows and induction (`claim_above_two_pow_96`).
-/

/-- The statement of the claim with a rational sum, for every `n`: the only two sets are
`{2, 3, 5}` and `{3, 4, 5, 7, 11}`. Solution.lean proves `claim` from it. -/
theorem claim_final : ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  claim_of_claimAt (claimAt_split 297 (2 ^ 96)
    (fun n A hn h1 h2 h3 => SmallRange.claim_small n hn A h1 h2 h3) mid_range_claim claim_above_two_pow_96)

/-
`claim_final` rests only on `propext`, `Classical.choice` and `Quot.sound`.  Solution.lean proves `claim` from it
with the import of this file.  Every file under parts/ is needed here.  Build with ONE process at a
time on a 6 GB machine: two big checks at once run out of memory.
-/
end

theorem OMA.solution : type_of% @Erdos542.erdos_542.variants.only_two := by
  intro n A ⟨hsub, hpair⟩ hsum
  refine claim_final n A (fun a ha => Finset.mem_Icc.mp (hsub ha)) (fun a ha b hb hne => hpair ha hb hne) ?_
  have h : ((1 : ℚ) : ℝ) < ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) := by push_cast; exact hsum
  exact Rat.cast_lt.mp h
