import OMAStatements.S_mo_404537_c2
-- Problem: mo-404537-c2
-- Upstream: open-math-agents statements/mo-404537-c2.lean (declaration OMA.S_mo_404537_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Parts 1-2: the unit group of a finite field is cyclic, so the kernel of x ↦ x^f has card gcd(q-1, f) (IsCyclic.card_powMonoidHom_ker); for part 2, x^(q+1)=1 ∧ x^f=1 iff x^gcd(f,q+1)=1, and gcd(f,q+1) | q+1 | q²-1. Parts 3-6: gcd(4,x) = gcd(4, x mod 4) and gcd(2,x) = gcd(2, x mod 2); compute q^n mod 4 from q mod 4 and the parity of n.
-/
namespace OMA.S_mo_404537_c2

theorem g4 (x : ℕ) : Nat.gcd 4 x = Nat.gcd 4 (x % 4) := by
  rw [Nat.gcd_comm 4 (x % 4), ← Nat.gcd_rec]

theorem g2 (x : ℕ) : Nat.gcd 2 x = Nat.gcd 2 (x % 2) := by
  rw [Nat.gcd_comm 2 (x % 2), ← Nat.gcd_rec]

theorem powEven (q k : ℕ) (hk : 0 < k) :
    q ^ (2 * k) % 4 = if q % 2 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> simp only [pow_mul]
  · rw [if_pos (by omega)]; simp [zero_pow (by omega : k ≠ 0)]
  · rw [if_neg (by omega)]; simp
  · rw [if_pos (by omega)]; norm_num
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; simp
  · rw [if_neg (by omega)]; norm_num; rw [Nat.pow_mod]; norm_num

theorem powOdd (q k : ℕ) :
    q ^ (2 * k + 1) % 4 = if q % 2 = 0 then (if k = 0 then q % 4 else 0) else q % 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · split_ifs <;> simp_all
  · rw [pow_succ, Nat.mul_mod, powEven q k hk]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [h, Nat.pos_iff_ne_zero.mp hk]
    · simp [h]

theorem sol_aux :
    (∀ (F : Type) [Field F] [Fintype F] (f : ℕ),
      Nat.card {x : Fˣ // x ^ f = 1} = f.gcd (Fintype.card F - 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (f q : ℕ), Fintype.card F = q ^ 2 →
      Nat.card {x : Fˣ // x ^ (q + 1) = 1 ∧ x ^ f = 1} = f.gcd (q + 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Even n → 0 < n → (Nat.gcd 2 (q - 1)) ^ 2 = Nat.gcd 4 (q ^ n - 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Odd n → Nat.gcd 4 (q - 1) = Nat.gcd 4 (q ^ n - 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Odd n → Nat.gcd 4 (q + 1) = Nat.gcd 4 (q ^ n + 1)) ∧
    (∀ q n : ℕ, 1 ≤ q → Even n → 0 < n → Nat.gcd 2 (q ^ 2 - 1) = Nat.gcd 4 (q ^ n + 1)) := by
  have P1 : ∀ (F : Type) [Field F] [Fintype F] (f : ℕ),
      Nat.card {x : Fˣ // x ^ f = 1} = f.gcd (Fintype.card F - 1) := by
    intro F _ _ f
    classical
    have h := IsCyclic.card_powMonoidHom_ker Fˣ f
    rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at h
    rw [Nat.gcd_comm, ← h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [MonoidHom.mem_ker])
  refine ⟨P1, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ f q hq
    have e : Nat.card {x : Fˣ // x ^ (q + 1) = 1 ∧ x ^ f = 1} =
        Nat.card {x : Fˣ // x ^ (f.gcd (q + 1)) = 1} := by
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [pow_gcd_eq_one]; exact and_comm)
    rw [e, P1, hq]
    apply Nat.gcd_eq_left
    refine (Nat.gcd_dvd_right f (q + 1)).trans ⟨q - 1, ?_⟩
    have := Nat.sq_sub_sq q 1
    simp only [one_pow] at this
    rw [this]
  · intro q n hq ⟨k, hk⟩ hn
    have hn' : n = 2 * k := by omega
    have hpe := powEven q k (by omega)
    have hp : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
    rw [g2, g4]
    have e1 : (q ^ n - 1) % 4 = (q ^ n % 4 + 3) % 4 := by omega
    rw [e1, hn', hpe]
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with h | h
    · rw [if_pos h, show (q - 1) % 2 = 1 by omega]; norm_num
    · rw [if_neg (by omega), show (q - 1) % 2 = 0 by omega]; norm_num
  · intro q n hq ⟨k, hk⟩
    have hpo := powOdd q k
    have hp : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
    rw [g4, g4 (q ^ n - 1)]
    have e1 : (q ^ n - 1) % 4 = (q ^ n % 4 + 3) % 4 := by omega
    have e2 : (q - 1) % 4 = (q % 4 + 3) % 4 := by omega
    rw [e1, e2, hk, hpo]
    split_ifs with h1 h2
    · rfl
    · rcases (by omega : q % 4 = 0 ∨ q % 4 = 2) with h | h <;> (rw [h]; norm_num)
    · rfl
  · intro q n hq ⟨k, hk⟩
    have hpo := powOdd q k
    rw [g4, g4 (q ^ n + 1)]
    have e1 : (q ^ n + 1) % 4 = (q ^ n % 4 + 1) % 4 := by omega
    have e2 : (q + 1) % 4 = (q % 4 + 1) % 4 := by omega
    rw [e1, e2, hk, hpo]
    split_ifs with h1 h2
    · rfl
    · rcases (by omega : q % 4 = 0 ∨ q % 4 = 2) with h | h <;> (rw [h]; norm_num)
    · rfl
  · intro q n hq ⟨k, hk⟩ hn
    have hn' : n = 2 * k := by omega
    have hpe := powEven q k (by omega)
    have hp2 := powEven q 1 (by omega)
    have hp : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    rw [g2, g4]
    have e1 : (q ^ n + 1) % 4 = (q ^ n % 4 + 1) % 4 := by omega
    have e2 : (q ^ 2 - 1) % 2 = (q ^ 2 % 4 + 1) % 2 := by omega
    rw [e1, e2, hn', hpe, show (2 : ℕ) = 2 * 1 from rfl, hp2]
    split_ifs <;> norm_num

end OMA.S_mo_404537_c2

theorem OMA.solution : type_of% @OMA.S_mo_404537_c2.main := OMA.S_mo_404537_c2.sol_aux
