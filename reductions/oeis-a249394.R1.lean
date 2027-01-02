import OMAStatements.S_oeis_a249394

-- Reduction oeis-a249394.R1 of A249394: Numbers k such that the k-th ménage number is prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a249394_R1

open Filter Finset Equiv OMA.S_oeis_a249394

/- For each prime p and residue r modulo p, the equation used in hit is
linear in the quotient n / p. We derive it from the seating definition below.
Write R t m for the odd indices in [5,m) avoiding all these equations with
p^t ≤ n!. All three estimates are cumulative, so empty blocks are allowed. -/

-- Lower sieve bound through the cube root of n!.
def H1 : Prop := by
  classical
  let A := fun p r : ℕ => ∑ i ∈ range p, (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
  let hit := fun n p : ℕ =>
      (p : ℤ) ∣ A p (n%p) + ((n/p : ℕ) : ℤ) * (A p (n%p+p) - A p (n%p))
  let R := fun t m : ℕ => (range m).filter fun n =>
    5 ≤ n ∧ Odd n ∧ ∀ p : ℕ, p.Prime → p^t ≤ n.factorial → ¬hit n p
  exact ∀ᶠ k : ℕ in atTop, k ≤ (R 3 (2^(2^k))).card

-- Upper sieve bound through the fourth root of n!.
def H2 : Prop := by
  classical
  let A := fun p r : ℕ => ∑ i ∈ range p, (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
  let hit := fun n p : ℕ =>
      (p : ℤ) ∣ A p (n%p) + ((n/p : ℕ) : ℤ) * (A p (n%p+p) - A p (n%p))
  let R := fun t m : ℕ => (range m).filter fun n =>
    5 ≤ n ∧ Odd n ∧ ∀ p : ℕ, p.Prime → p^t ≤ n.factorial → ¬hit n p
  exact ∃ a : ℕ, ∀ᶠ k : ℕ in atTop, (R 4 (2^(2^k))).card ≤ a*k

-- A strict margin for the loss from primes in the cube-root to square-root band.
def H3 : Prop := by
  classical
  let A := fun p r : ℕ => ∑ i ∈ range p, (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
  let hit := fun n p : ℕ =>
      (p : ℤ) ∣ A p (n%p) + ((n/p : ℕ) : ℤ) * (A p (n%p+p) - A p (n%p))
  let R := fun t m : ℕ => (range m).filter fun n =>
    5 ≤ n ∧ Odd n ∧ ∀ p : ℕ, p.Prime → p^t ≤ n.factorial → ¬hit n p
  let D := fun m : ℕ => (R 4 m).filter fun n =>
    ∃ p : ℕ, p.Prime ∧ n.factorial < p^3 ∧ p^2 ≤ n.factorial ∧ hit n p
  exact ∃ b : ℕ, ∀ᶠ k : ℕ in atTop, (b+1) * (D (2^(2^k))).card ≤ b*k

-- Compose the inverse with the forbidden rotation. This bijection exchanges
-- signs for even n. The other n - 2 rotations give a lower bound on the count.
lemma allowed_rot {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∀ i : Fin n, σ i ≠ i ∧ (σ i).val ≠ (i.val + 1) % n) ↔
    (∀ i : Fin n, σ i ≠ i ∧ σ i ≠ finRotate n i) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt hn]
  simp only [finRotate_apply, Ne, Fin.ext_iff, Fin.val_add, h1]

lemma rot_inv_good {n : ℕ} (t σ : Equiv.Perm (Fin n)) :
    (∀ i, (t * σ⁻¹) i ≠ i ∧ (t * σ⁻¹) i ≠ t i) ↔
    (∀ i, σ i ≠ i ∧ σ i ≠ t i) := by
  rw [← σ.forall_congr_right]
  have hinv (i) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  simp only [Perm.mul_apply, hinv, ne_eq, t.injective.eq_iff]
  exact forall_congr' fun i => ⟨fun h => ⟨Ne.symm h.2, Ne.symm h.1⟩, fun h => ⟨Ne.symm h.2, Ne.symm h.1⟩⟩

lemma menage_even (n : ℕ) (hn : 2 ≤ n) (he : Even n) : Even (menageNumber n) := by
  classical
  let s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ i, σ i ≠ i ∧ (σ i).val ≠ (i.val + 1) % n)
  let p := fun σ : Equiv.Perm (Fin n) => Perm.sign σ = 1
  have ht : Perm.sign (finRotate n) = -1 := by
    rw [sign_finRotate]
    apply Odd.neg_one_pow
    rcases he with ⟨k, hk⟩
    exact ⟨k-1, by omega⟩
  have heq : (s.filter p).card = (s.filter (fun σ => ¬ p σ)).card := by
    apply Finset.card_equiv ((Equiv.inv _).trans (Equiv.mulLeft (finRotate n)))
    intro σ
    change σ ∈ s.filter p ↔ (finRotate n * σ⁻¹) ∈ s.filter (fun a => ¬ p a)
    simp only [s, p, mem_filter, mem_univ, true_and, allowed_rot hn, rot_inv_good,
      map_mul, Perm.sign_inv, ht, neg_one_mul]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  have hs := Finset.card_filter_add_card_filter_not (s := s) p
  change Even s.card
  exact ⟨_, by rw [← hs, ← heq]⟩

lemma menage_lower (n : ℕ) (hn : 2 ≤ n) : n - 2 ≤ menageNumber n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt hn]
  let s := (Finset.univ : Finset (Fin n)).erase 0 |>.erase 1
  have hc : s.card = n - 2 := by
    have hne : (1 : Fin n) ≠ 0 := by intro h; rw [h] at h1; simp at h1
    unfold s
    rw [card_erase_of_mem (by simp [hne]), card_erase_of_mem (mem_univ _)]
    simp [Nat.sub_sub]
  rw [← hc]
  unfold menageNumber
  apply Finset.card_le_card_of_injOn (fun a : Fin n => Equiv.addRight a)
  · intro a ha
    simp only [s, Finset.mem_coe, mem_erase] at ha
    rw [Finset.mem_coe, mem_filter, allowed_rot hn]
    exact ⟨mem_univ _, fun i => by simp [finRotate_apply, ha.1, ha.2.1]⟩
  · intro a _ b _ hab
    simpa using DFunLike.congr_fun hab (0 : Fin n)

lemma prime_odd (n : ℕ) (hn : 6 ≤ n) (hp : (menageNumber n).Prime) : Odd n := by
  have h := menage_lower n (by omega)
  rcases Nat.even_or_odd n with he | ho
  · have hm := Nat.even_iff.mp (menage_even n (by omega) he)
    have hp' := hp.eq_two_or_odd
    omega
  · exact ho

-- The forbidden cells lie on a cycle. Along a path of m cells, choosing i
-- pairwise nonadjacent cells gives binom(m + 1 - i, i) choices. We prove the
-- resulting alternating formula by the recurrence for deleting the last cell.
lemma path_recurrence (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (m d : ℕ) : F (m+1) d = F m d - F (m-1) (d-1) := by
  cases m with
  | zero => simp [hF, sum_range_succ, sub_eq_add_neg]
  | succ m =>
    rw [hF, hF, hF, Nat.succ_sub_one]
    conv_lhs => rw [sum_range_succ', sum_range_succ _ (m+1)]
    conv_rhs => rw [sum_range_succ']
    have hzero : (m + 1 + 1 + 1 - (m + 1 + 1)).choose (m + 1 + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show m + 1 + 1 + 1 - (i + 1) = (m + 1 - i).succ by omega,
      Nat.choose_succ_succ, show m + 1 + 1 - (i+1) = m+1-i by omega,
      show d-(i+1) = d-1-i by omega, pow_succ, Nat.cast_add]
    ring

-- T s τ a m keeps the rows outside s fixed as in τ. The path runs through
-- cells (j / 2, (j + 1) / 2) for a ≤ j < a + m, with integer division.
lemma path_zero {n : ℕ}
    (T : Finset (Fin n) → Perm (Fin n) → ℕ → ℕ → Finset (Perm (Fin n)))
    (hT : ∀ s τ a m σ, σ ∈ T s τ a m ↔
      (∀ x ∉ s, σ x = τ x) ∧
      ∀ i < m, ∀ x : Fin n, x.val = (a+i)/2 → (σ x).val ≠ (a+i+1)/2)
    (s : Finset (Fin n)) (τ : Perm (Fin n)) (a : ℕ) :
    (T s τ a 0).card = s.card.factorial := by
  rw [← card_perms_of_finset]
  symm
  apply Finset.card_equiv (Equiv.mulLeft τ)
  intro σ
  rw [mem_perms_of_finset_iff, hT]
  simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
  change (∀ ⦃x⦄, σ x ≠ x → x ∈ s) ↔ ∀ x ∉ s, τ (σ x) = τ x
  simp only [τ.injective.eq_iff]
  exact ⟨fun h x hx => by_contra fun hne => hx (h hne),
    fun h _ hne => by_contra fun hx => hne (h _ hx)⟩

lemma path_pin {n : ℕ}
    (T : Finset (Fin n) → Perm (Fin n) → ℕ → ℕ → Finset (Perm (Fin n)))
    (hT : ∀ s τ a m σ, σ ∈ T s τ a m ↔
      (∀ x ∉ s, σ x = τ x) ∧
      ∀ i < m, ∀ x : Fin n, x.val = (a+i)/2 → (σ x).val ≠ (a+i+1)/2)
    (s : Finset (Fin n)) (τ : Perm (Fin n)) (a m : ℕ) (hm : a + m + 1 < 2*n)
    (hs : ∀ i < m+1, ∀ x ∉ s, x.val ≠ (a+i)/2 ∧ (τ x).val ≠ (a+i+1)/2) :
    let x : Fin n := ⟨(a+m)/2, by omega⟩
    let y : Fin n := ⟨(a+m+1)/2, by omega⟩
    (T s τ a m).filter (fun σ => σ x = y) =
      T (s.erase x) (τ * Equiv.swap x (τ.symm y)) a (m-1) := by
  intro x y
  have hx : x.val = (a+m)/2 := rfl
  have hy : y.val = (a+m+1)/2 := rfl
  have hout (z : Fin n) (hz : z ∉ s) : (τ * swap x (τ.symm y)) z = τ z := by
    obtain ⟨h₁,h₂⟩ := hs m (by omega) z hz
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
    · exact fun h => h₁ (h ▸ hx)
    · exact fun h => h₂ (congrArg Fin.val ((τ.eq_symm_apply).mp h) |>.trans hy)
  ext σ
  rw [mem_filter, hT, hT]
  constructor
  · rintro ⟨⟨hfixed, hpath⟩, hyx⟩
    refine ⟨?_, fun i hi => hpath i (by omega)⟩
    intro z hz
    by_cases h : z = x
    · subst z; simp [hyx]
    · have hz' : z ∉ s := fun hzs => hz (mem_erase.mpr ⟨h, hzs⟩)
      rw [hout z hz', hfixed z hz']
  · rintro ⟨hfixed, hpath⟩
    have hxy : σ x = y := by simpa using hfixed x (by simp)
    refine ⟨⟨fun z hz => ?_, ?_⟩, hxy⟩
    · rw [hfixed z (by simp [hz]), hout z hz]
    · intro i hi z hz hbad
      by_cases h : i < m-1
      · exact hpath i h z hz hbad
      have hlast : i+1 = m := by omega
      have hor : (z = x ∧ σ z ≠ y) ∨ (z ≠ x ∧ σ z = y) := by
        simp only [Fin.ext_iff]
        omega
      rcases hor with ⟨rfl, hn⟩ | ⟨hne, he⟩
      · exact hn hxy
      · exact hne (σ.injective (he.trans hxy.symm))

-- If the last cell is used, the preceding cell is automatically avoided.
-- Swapping two inputs of τ pins that last cell while preserving earlier pins.
lemma path_eval {n : ℕ}
    (T : Finset (Fin n) → Perm (Fin n) → ℕ → ℕ → Finset (Perm (Fin n)))
    (hT : ∀ s τ a m σ, σ ∈ T s τ a m ↔
      (∀ x ∉ s, σ x = τ x) ∧
      ∀ i < m, ∀ x : Fin n, x.val = (a+i)/2 → (σ x).val ≠ (a+i+1)/2)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (s : Finset (Fin n)) (τ : Perm (Fin n)) (a m : ℕ) (hm : a + m < 2*n)
    (hs : ∀ i < m, ∀ x ∉ s, x.val ≠ (a+i)/2 ∧ (τ x).val ≠ (a+i+1)/2) :
    ((T s τ a m).card : ℤ) = F m s.card := by
  induction m using Nat.strong_induction_on generalizing s τ with
  | h m ih =>
    cases m with
    | zero =>
      rw [path_zero T hT, hF]
      simp
    | succ m =>
      let x : Fin n := ⟨(a+m)/2, by omega⟩
      let y : Fin n := ⟨(a+m+1)/2, by omega⟩
      let ρ := τ * swap x (τ.symm y)
      have hx : x.val = (a+m)/2 := rfl
      have hy : y.val = (a+m+1)/2 := rfl
      have hxmem : x ∈ s := by_contra fun h => (hs m (by omega) x h).1 hx
      have hneg : ((T s τ a m).filter fun σ => ¬ σ x = y) = T s τ a (m+1) := by
        ext σ
        rw [mem_filter, hT, hT]
        constructor
        · rintro ⟨⟨hf,hp⟩,hne⟩
          refine ⟨hf, fun i hi z hz hbad => ?_⟩
          by_cases h : i < m
          · exact hp i h z hz hbad
          have he : i = m := by omega
          subst i
          have : z = x := Fin.ext (hz.trans hx.symm)
          subst z
          exact hne (Fin.ext (hbad.trans hy.symm))
        · rintro ⟨hf,hp⟩
          exact ⟨⟨hf,fun i hi => hp i (by omega)⟩, fun e =>
            hp m (by omega) x hx (by rw [e,hy])⟩
      have hs' : ∀ i < m-1, ∀ z ∉ s.erase x,
          z.val ≠ (a+i)/2 ∧ (ρ z).val ≠ (a+i+1)/2 := by
        intro i hi z hz
        by_cases e : z = x
        · subst z
          have he : ρ x = y := by simp [ρ]
          rw [he,hx,hy]
          omega
        have hz' : z ∉ s := fun hh => hz (mem_erase.mpr ⟨e,hh⟩)
        have hne : z ≠ τ.symm y := fun h =>
          (hs m (by omega) z hz').2 ((congrArg Fin.val (τ.eq_symm_apply.mp h)).trans hy)
        unfold ρ
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne e hne]
        exact hs i (by omega) z hz'
      have hc := card_filter_add_card_filter_not (s := T s τ a m) (fun σ => σ x = y)
      rw [hneg, path_pin T hT s τ a m (by omega) hs] at hc
      have h1 := ih m (by omega) s τ (by omega) (fun i hi => hs i (by omega))
      have h2 := ih (m-1) (by omega) (s.erase x) ρ (by omega) hs'
      rw [card_erase_of_mem hxmem] at h2
      rw [path_recurrence F hF, ← h1, ← h2]
      change (T (s.erase x) ρ a (m-1)).card + (T s τ a (m+1)).card = _ at hc
      omega

-- First omit the wraparound cell (n - 1, 0). Subtract permutations using
-- that cell, which removes both of its neighbors from the remaining path.
lemma cycle_path {n : ℕ}
    (T : Finset (Fin n) → Perm (Fin n) → ℕ → ℕ → Finset (Perm (Fin n)))
    (hT : ∀ s τ a m σ, σ ∈ T s τ a m ↔
      (∀ x ∉ s, σ x = τ x) ∧
      ∀ i < m, ∀ x : Fin n, x.val = (a+i)/2 → (σ x).val ≠ (a+i+1)/2)
    (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (hn : 2 ≤ n) :
    (menageNumber n : ℤ) = F (2*n-1) n - F (2*n-3) (n-1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨n-1, by omega⟩
  have hz : z.val = n-1 := rfl
  let s := (Finset.univ : Finset (Fin n)).erase z
  have hs (x : Fin n) (hx : x ∉ s) : x = z := by simpa [s] using hx
  let u := T Finset.univ 1 0 (2*n-1)
  have hpos : (u.filter fun σ => σ z = 0) = T s (swap z 0) 1 (2*n-3) := by
    ext σ
    unfold u
    rw [mem_filter, hT, hT]
    constructor
    · rintro ⟨⟨_, hp⟩, he⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hs x hx, swap_apply_left, he]
      · intro i hi x hx hbad
        exact hp (1+i) (by omega) x (by omega) (by omega)
    · rintro ⟨hf,hp⟩
      have he : σ z = 0 := by simpa using hf z (by simp [s])
      have he' : (σ z).val = 0 := by simp [he]
      refine ⟨⟨by simp, ?_⟩, he⟩
      intro i hi x hx hbad
      by_cases h : i = 0
      · have : x = z := σ.injective (Fin.ext (by omega))
        subst x; omega
      by_cases h' : i = 2*n-2
      · have : x = z := Fin.ext (by omega)
        subst x; omega
      exact hp (i-1) (by omega) x (by omega) (by omega)
  have hneg : (u.filter fun σ => ¬ σ z = 0).card = menageNumber n := by
    unfold menageNumber
    congr 1
    ext σ
    unfold u
    rw [mem_filter, hT, mem_filter]
    constructor
    · rintro ⟨⟨_,hp⟩,hne⟩
      refine ⟨mem_univ _, fun i => ⟨?_,?_⟩⟩
      · intro he
        apply hp (2*i.val) (by omega) i (by omega)
        rw [he]
        omega
      · intro he
        by_cases h : i.val+1 < n
        · rw [Nat.mod_eq_of_lt h] at he
          exact hp (2*i.val+1) (by omega) i (by omega) (by omega)
        · rw [show i.val+1 = n by omega, Nat.mod_self] at he
          have : i = z := Fin.ext (by omega)
          subst i
          exact hne (Fin.ext he)
    · rintro ⟨_,hp⟩
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · intro i hi x hx hbad
        obtain ⟨hx1,hx2⟩ := hp x
        by_cases h : (σ x).val = x.val
        · exact hx1 (Fin.ext h)
        · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < n)] at hx2
          omega
      · intro he
        have h := (hp z).2
        rw [show z.val+1 = n by omega, Nat.mod_self, he] at h
        exact h rfl
  have h₁ := path_eval T hT F hF univ 1 0 (2*n-1) (by omega) (by simp)
  rw [card_univ, Fintype.card_fin] at h₁
  have h₂ := path_eval T hT F hF s (swap z 0) 1 (2*n-3) (by omega) (by
    intro i hi x hx
    rw [hs x hx, swap_apply_left, hz, Fin.val_zero]
    omega)
  rw [show s.card = n-1 by simp [s]] at h₂
  have hc := card_filter_add_card_filter_not (s := u) (fun σ => σ z = 0)
  rw [hpos, hneg] at hc
  change (u.card : ℤ) = _ at h₁
  omega

lemma menage_formula (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (n : ℕ) (hn : 2 ≤ n) :
    (menageNumber n : ℤ) = F (2*n-1) n - F (2*n-3) (n-1) := by
  classical
  let T := fun (s : Finset (Fin n)) (τ : Perm (Fin n)) (a m : ℕ) =>
    Finset.univ.filter (fun σ : Perm (Fin n) =>
      (∀ x ∉ s, σ x = τ x) ∧
      ∀ i < m, ∀ x : Fin n, x.val = (a+i)/2 → (σ x).val ≠ (a+i+1)/2)
  exact cycle_path T (by intros; simp [T]) F hF hn

-- Reverse both sums to put i! in the i-th summand of the signed answer.
lemma path_reflect (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (d : ℕ) (hd : 1 ≤ d) :
    (-1 : ℤ)^d * F (2*d-1) d =
      ∑ i ∈ range (d+1), (-1 : ℤ)^i * ((d+i).choose (2*i) : ℤ) * (i.factorial : ℤ) := by
  rw [hF, show 2*d-1+1=2*d by omega]
  let f := fun i : ℕ => (-1 : ℤ)^i * ((2*d-i).choose i : ℤ) * ((d-i).factorial : ℤ)
  have cut : ∑ i ∈ range (d+1), f i = ∑ i ∈ range (2*d), f i := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    simp [f, Nat.choose_eq_zero_of_lt (show 2*d-i < i by omega)]
  rw [← cut, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have he : (-1 : ℤ)^d * (-1 : ℤ)^(d-i) = (-1 : ℤ)^i := by
    rw [← pow_add, show d+(d-i) = 2*(d-i)+i by omega, pow_add, pow_mul]
    norm_num
  dsimp [f]
  rw [show 2*d-(d-i)=d+i by omega,
    show d-(d-i)=i by omega, ← mul_assoc, ← mul_assoc, he]
  rw [← Nat.choose_symm (show 2*i ≤ d+i by omega), show d+i-2*i=d-i by omega]

lemma signed_menage (F : ℕ → ℕ → ℤ)
    (hF : ∀ m d, F m d = ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ))
    (n : ℕ) (hn : 2 ≤ n) :
    (-1 : ℤ)^n * (menageNumber n : ℤ) =
      ∑ i ∈ range (n+1), (-1 : ℤ)^i *
        (((n+i).choose (2*i) + (n+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ) := by
  rw [menage_formula F hF n hn, mul_sub, path_reflect F hF n (by omega)]
  have hsgn : (-1 : ℤ)^n = -(-1 : ℤ)^(n-1) := by
    nth_rw 1 [show n=n-1+1 by omega]
    simp [pow_succ]
  rw [hsgn, neg_mul, sub_neg_eq_add, show 2*n-3=2*(n-1)-1 by omega,
    path_reflect F hF (n-1) (by omega), show n-1+1=n by omega]
  have hz : (n-1+n).choose (2*n) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have he : (∑ i ∈ range (n+1), (-1 : ℤ)^i * ((n-1+i).choose (2*i) : ℤ) * (i.factorial : ℤ)) =
      ∑ i ∈ range n, (-1 : ℤ)^i * ((n-1+i).choose (2*i) : ℤ) * (i.factorial : ℤ) := by
    rw [sum_range_succ, hz]
    simp
  rw [← he, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show n-1+i=n+i-1 by omega, Nat.cast_add]
  ring

-- For i < p the lower argument 2i has at most two base-p digits.
-- Lucas thus makes each term affine modulo p in the quotient of n by p.
lemma choose_affine {p k : ℕ} (hp : p.Prime) (hk : k < 2*p) (a b : ℕ) :
    ((a+p*b).choose k : ℤ) ≡
      (a.choose k : ℤ) + (b : ℤ) * (((a+p).choose k : ℤ) - (a.choose k : ℤ)) [ZMOD (p : ℤ)] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hc (x : ℕ) : (x.choose k : ℤ) ≡
      (((x%p).choose (k%p) * (x/p).choose (k/p) : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    Int.natCast_modEq_iff.mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
  refine (hc _).trans (Int.ModEq.trans ?_ ((hc a).add (((hc (a+p)).sub (hc a)).mul_left (b : ℤ))).symm)
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos, Nat.add_mod_right,
    Nat.add_div_right _ hp.pos]
  have h : k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hk
  have h0 := Nat.zero_le (k / p)
  rcases (show k / p = 0 ∨ k / p = 1 by omega) with h' | h' <;>
    simp only [h', Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] <;> ring_nf <;> rfl

lemma term_affine {p i : ℕ} (hp : p.Prime) (hi : i < p) (a b : ℕ) :
    let g := fun r i : ℕ => (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
    g (a+p*b) i ≡ g a i + (b : ℤ) * (g (a+p) i - g a i) [ZMOD (p : ℤ)] := by
  intro g
  have e₁ := choose_affine hp (show 2*i < 2*p by omega) (a+i) b
  rw [show a+i+p*b = a+p*b+i by omega, show a+i+p = a+p+i by omega] at e₁
  have e₂ : ((a+p*b+i-1).choose (2*i) : ℤ) ≡
      ((a+i-1).choose (2*i) : ℤ) + (b : ℤ) *
        (((a+p+i-1).choose (2*i) : ℤ) - ((a+i-1).choose (2*i) : ℤ)) [ZMOD (p : ℤ)] := by
    by_cases h : i = 0
    · simp [h, Int.ModEq.refl]
    · have ha := choose_affine hp (show 2*i < 2*p by omega) (a+i-1) b
      rwa [show a+i-1+p*b = a+p*b+i-1 by omega, show a+i-1+p = a+p+i-1 by omega] at ha
  simp only [g, Nat.cast_add]
  refine (((e₁.add e₂).mul_left ((-1 : ℤ)^i)).mul_right (i.factorial : ℤ)).trans ?_
  ring_nf
  rfl

-- All terms with i ≥ p vanish modulo p because of i!. The two samples
-- at r and r + p determine every lift of r, including constant classes.
lemma local_dvd (A : ℕ → ℕ → ℤ)
    (hA : ∀ p r, A p r = ∑ i ∈ range p, (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ))
    {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    p ∣ menageNumber n ↔
    (p : ℤ) ∣ A p (n%p) + ((n/p : ℕ) : ℤ) * (A p (n%p+p) - A p (n%p)) := by
  let F := fun m d : ℕ => ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ)
  let g := fun r i : ℕ => (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
  have hmain : (-1 : ℤ)^n * (menageNumber n : ℤ) = ∑ i ∈ range (n+1), g n i :=
    signed_menage F (by intros; rfl) n hn
  have hcut : (∑ i ∈ range (n+1), g n i) ≡ (∑ i ∈ range p, g n i) [ZMOD (p : ℤ)] := by
    rcases le_total p (n+1) with h | h
    · rw [← sum_range_add_sum_Ico (g n) h]
      have hz : (∑ i ∈ Ico p (n+1), g n i) ≡ 0 [ZMOD (p : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        apply Finset.dvd_sum
        exact fun i hi => dvd_mul_of_dvd_right
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos (mem_Ico.mp hi).1)) _
      simpa using (Int.ModEq.refl (n := (p : ℤ)) (∑ i ∈ range p, g n i)).add hz
    · have he : ∑ i ∈ range (n+1), g n i = ∑ i ∈ range p, g n i := by
        apply sum_subset (range_mono h)
        intro i _ hi
        rw [mem_range] at hi
        simp [g, Nat.choose_eq_zero_of_lt (show n+i < 2*i by omega),
          Nat.choose_eq_zero_of_lt (show n+i-1 < 2*i by omega)]
      rw [he]
  have hmod (a b : ℕ) : (∑ i ∈ range p, g (a+p*b) i) ≡
      A p a + (b : ℤ) * (A p (a+p) - A p a) [ZMOD (p : ℤ)] := by
    rw [hA, hA, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply Int.ModEq.sum
    exact fun i hi => term_affine hp (mem_range.mp hi) a b
  have hsgn : (p : ℤ) ∣ (-1 : ℤ)^n * (menageNumber n : ℤ) ↔ p ∣ menageNumber n := by
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul, Int.natCast_dvd_natCast]
    · rw [h.neg_one_pow, neg_one_mul, Int.dvd_neg, Int.natCast_dvd_natCast]
  rw [← hsgn, hmain]
  have h := hmod (n%p) (n/p)
  rw [Nat.mod_add_div] at h
  exact (hcut.trans h).dvd_iff

-- When n = 2d + 1, freely permute the first d inputs before shifting by
-- d + 1. Every resulting permutation avoids both forbidden positions.
lemma many_rotations (d : ℕ) (hd : 1 ≤ d) :
    d.factorial ≤ menageNumber (2*d+1) := by
  classical
  let s := (univ : Finset (Fin (2*d+1))).filter fun i => i.val < d
  have hc : s.card = d := by
    have h : s.card = (range d).card := by
      apply card_bij (fun i _ => i.val)
      · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
      · exact fun i _ j _ he => Fin.ext he
      · intro b hb
        rw [mem_range] at hb
        exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
    simpa using h
  let t : Fin (2*d+1) := ⟨d+1,by omega⟩
  have ht : t.val = d+1 := rfl
  have he : (permsOfFinset s).card = d.factorial := by rw [card_perms_of_finset, hc]
  rw [← he]
  unfold menageNumber
  apply card_le_card_of_injOn (fun σ => Equiv.addRight t * σ)
  · intro σ hσ
    have hmem {j} (hj : σ j ≠ j) : j ∈ s := mem_perms_of_finset_iff.mp hσ hj
    rw [mem_coe,mem_filter]
    refine ⟨mem_univ _, fun i => ?_⟩
    change σ i + t ≠ i ∧ (σ i + t).val ≠ _
    by_cases h : σ i = i
    · rw [h]
      apply And.intro
      · intro e
        have hz : t = 0 := add_left_cancel (show i+t=i+0 by simpa using e)
        rw [hz,Fin.val_zero] at ht
        omega
      · have h1 : (1 : Fin (2*d+1)).val = 1 := by simp; omega
        intro e
        have h1' : i+t=i+1 := Fin.ext (by rwa [Fin.val_add _ 1,h1])
        have h1'' := add_left_cancel h1'
        rw [h1'',h1] at ht
        omega
    · have hi := (mem_filter.mp (hmem h)).2
      have hσi := (mem_filter.mp (hmem (show σ (σ i) ≠ σ i from fun h' => h (σ.injective h')))).2
      simp only [ne_eq, Fin.ext_iff, Fin.val_add, ht,
        Nat.mod_eq_of_lt (show (σ i).val + (d+1) < 2*d+1 by omega),
        Nat.mod_eq_of_lt (show i.val + 1 < 2*d+1 by omega)]
      omega
  · exact fun _ _ _ _ h => mul_left_cancel h

lemma factorial_cube (d : ℕ) (hd : 11 ≤ d) :
    (2*d+1).factorial < d.factorial^3 := by
  induction d, hd using Nat.le_induction with
  | base => decide +kernel
  | succ d hd ih =>
    rw [show 2*(d+1)+1 = (2*d+1)+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ (2*d+1), Nat.factorial_succ d, mul_pow,
      ← mul_assoc]
    have h : (2*d+1+1+1) * (2*d+1+1) ≤ (d+1)^3 := by
      nlinarith [Nat.mul_le_mul_left (d*d) hd]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
      (Nat.mul_lt_mul_of_pos_left ih (by positivity))

lemma upper_factorial (n : ℕ) : menageNumber n ≤ n.factorial := by
  classical
  unfold menageNumber
  apply le_trans (card_filter_le _ _)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]

lemma cube_bound (n : ℕ) (hn : 5 ≤ n) (ho : Odd n) :
    n.factorial < (menageNumber n)^3 := by
  rcases ho with ⟨d,rfl⟩
  by_cases hd : 11 ≤ d
  · exact lt_of_lt_of_le (factorial_cube d hd)
      (Nat.pow_le_pow_left (many_rotations d (by omega)) _)
  · let F := fun m d : ℕ => ∑ i ∈ range (m+1),
      (-1 : ℤ)^i * ((m+1-i).choose i : ℤ) * ((d-i).factorial : ℤ)
    have hm := menage_formula F (by intros; rfl) (2*d+1) (by omega)
    have he : menageNumber (2*d+1) = (F (2*(2*d+1)-1) (2*d+1) -
        F (2*(2*d+1)-3) (2*d+1-1)).toNat := by rw [← hm, Int.toNat_natCast]
    rw [he]
    simp only [F, Nat.choose_eq_descFactorial_div_factorial]
    have hlo : 2 ≤ d := by omega
    interval_cases d <;> decide +kernel

-- Every composite surviving the cube-root sieve has a least prime factor
-- in the indicated band. To bound losses we charge all band hits that
-- survive the weaker fourth-root sieve, counting an index only once.
lemma sieve_counts (hit : ℕ → ℕ → Prop)
    (hhit : ∀ n p, 5 ≤ n → p.Prime → (hit n p ↔ p ∣ menageNumber n))
    (R : ℕ → ℕ → Finset ℕ) (D : ℕ → Finset ℕ)
    (hR : ∀ t m n, n ∈ R t m ↔ n < m ∧ 5 ≤ n ∧ Odd n ∧
      ∀ p : ℕ, p.Prime → p^t ≤ n.factorial → ¬hit n p)
    (hD : ∀ m n, n ∈ D m ↔ n ∈ R 4 m ∧
      ∃ p : ℕ, p.Prime ∧ n.factorial < p^3 ∧ p^2 ≤ n.factorial ∧ hit n p)
    (m : ℕ) : (R 3 m).card ≤ primeMenageCountBelow m + (D m).card ∧
      primeMenageCountBelow m ≤ 5 + (R 4 m).card := by
  classical
  let P := (range m).filter fun n => 2 ≤ n ∧ (menageNumber n).Prime
  have hP (n : ℕ) : n ∈ P ↔ n < m ∧ 2 ≤ n ∧ (menageNumber n).Prime := by
    simp [P]
  have hlow : R 3 m ⊆ P ∪ D m := by
    intro n hn
    obtain ⟨hnm,hn5,ho,hs⟩ := (hR 3 m n).mp hn
    by_cases hp : (menageNumber n).Prime
    · exact mem_union_left _ ((hP n).mpr ⟨hnm, by omega, hp⟩)
    have hu := menage_lower n (by omega)
    let q := (menageNumber n).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqhit : hit n q := (hhit n q hn5 hq).mpr (Nat.minFac_dvd _)
    have hq3 : n.factorial < q^3 := lt_of_not_ge fun h => hs q hq h hqhit
    have hq2 : q^2 ≤ n.factorial :=
      (Nat.minFac_sq_le_self (by omega) hp).trans (upper_factorial n)
    refine mem_union_right _ ((hD m n).mpr ⟨(hR 4 m n).mpr
      ⟨hnm,hn5,ho,?_⟩, q,hq,hq3,hq2,hqhit⟩)
    exact fun p hpr h => hs p hpr ((Nat.pow_le_pow_right hpr.pos (by decide : 3 ≤ 4)).trans h)
  have hupp : P ⊆ range 5 ∪ R 4 m := by
    intro n hn
    obtain ⟨hnm,hn2,hp⟩ := (hP n).mp hn
    rcases lt_or_ge n 5 with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    have ho : Odd n := by
      rcases eq_or_lt_of_le h with h'|h'
      · rw [← h']; exact ⟨2,rfl⟩
      exact prime_odd n h' hp
    refine mem_union_right _ ((hR 4 m n).mpr ⟨hnm,h,ho,?_⟩)
    intro p hpr hpow hhit'
    have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp ((hhit n p h hpr).mp hhit')
    have h3 := (Nat.pow_le_pow_right hpr.pos (by decide : 3 ≤ 4)).trans hpow
    rw [he] at h3
    exact (cube_bound n h ho).not_ge h3
  have h₁ := (card_le_card hlow).trans (card_union_le _ _)
  have h₂ := (card_le_card hupp).trans (card_union_le _ _)
  rw [card_range] at h₂
  exact ⟨h₁,h₂⟩

-- Count strict interval increments, then compare the logarithmic scale
-- with the integer index of a double-exponential endpoint.
lemma odd_interval (m n : ℕ) (hm : 6 ≤ m) (h : m ≤ n) :
    primeMenageCountBelow m +
      ((Ico m n).filter fun i => Odd i ∧ (menageNumber i).Prime).card =
      primeMenageCountBelow n := by
  classical
  let P := fun i => 2 ≤ i ∧ (menageNumber i).Prime
  have he : ((Ico m n).filter fun i => Odd i ∧ (menageNumber i).Prime) =
      (Ico m n).filter P := by
    apply filter_congr
    intro i hi
    have hi' := (mem_Ico.mp hi).1
    exact ⟨fun hh => ⟨by omega,hh.2⟩, fun hh => ⟨prime_odd i (by omega) hh.2,hh.2⟩⟩
  rw [he]
  unfold primeMenageCountBelow
  simp only [card_filter]
  exact sum_range_add_sum_Ico (fun i => if P i then 1 else 0) h

lemma counts_mono {m n : ℕ} (hm : 6 ≤ m) (h : m ≤ n) :
    primeMenageCountBelow m ≤ primeMenageCountBelow n :=
  Nat.le.intro (odd_interval m n hm h)

lemma log_boundary (k : ℕ) :
    Real.log (Real.log ((2^(2^k) : ℕ) : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [Real.log_mul (by positivity) h.ne', Real.log_pow]

lemma log_window {k m : ℕ} (hk : 4 ≤ k) (hlo : 2^(2^k) ≤ m)
    (hhi : m < 2^(2^(k+1))) :
    (k : ℝ) ≤ 4 * Real.log (Real.log (m : ℝ)) ∧
    Real.log (Real.log (m : ℝ)) ≤ 2 * (k : ℝ) := by
  have hl : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hll : -1 ≤ Real.log (Real.log 2) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hl
    rw [one_div, Real.log_inv] at h
    linarith
  have hlu := Real.log_le_self (show 0 ≤ Real.log 2 by linarith)
  have hm : (1 : ℝ) < ((2^(2^k) : ℕ) : ℝ) := by
    push_cast
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have h1 : ((2^(2^k) : ℕ) : ℝ) ≤ m := by exact_mod_cast hlo
  have h2 : (m : ℝ) ≤ ((2^(2^(k+1)) : ℕ) : ℝ) := by exact_mod_cast hhi.le
  have l := Real.log_le_log (Real.log_pos hm) (Real.log_le_log (by linarith) h1)
  have u := Real.log_le_log (Real.log_pos (hm.trans_le h1)) (Real.log_le_log (by linarith) h2)
  rw [log_boundary] at l u
  push_cast at u
  have hk' : 4 ≤ (k : ℝ) := by exact_mod_cast hk
  constructor <;> nlinarith

lemma from_endpoints (a b : ℕ)
    (he : ∀ᶠ k : ℕ in atTop,
      k ≤ (b+1) * primeMenageCountBelow (2^(2^k)) ∧
      primeMenageCountBelow (2^(2^k)) ≤ 5 + a*k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop,
        let scale := Real.log (Real.log (m : ℝ))
        c * scale ≤ (primeMenageCountBelow m : ℝ) ∧
          (primeMenageCountBelow m : ℝ) ≤ C * scale := by
  refine ⟨1 / (2 * ((b:ℝ)+1)), 8 * ((a:ℝ)+5), by positivity, by positivity, ?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  refine eventually_atTop.2 ⟨2^(2^(K+4)), fun m hm => ?_⟩
  let k := Nat.log 2 (Nat.log 2 m)
  have hk : K+4 ≤ k :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hm)
  have hm2 : 2 ≤ m := le_trans (Nat.le_self_pow (by positivity) _) hm
  have hlo : 2^(2^k) ≤ m := by
    have hn := Nat.log_pos (by decide : 1 < 2) hm2
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self 2 hn.ne')).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hhi : m < 2^(2^(k+1)) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 m))
  have ht : 6 ≤ 2^(2^k) := le_trans (by decide : 6 ≤ 2^(2^4))
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hl := (hK k (by omega)).1.trans
    (Nat.mul_le_mul_left (b+1) (counts_mono ht hlo))
  have hu := (counts_mono (ht.trans hlo) hhi.le).trans (hK (k+1) (by omega)).2
  obtain ⟨hL,hU⟩ := log_window (by omega) hlo hhi
  have hk' : 4 ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
  have hl' : (k : ℝ) ≤ ((b:ℝ)+1) * (primeMenageCountBelow m : ℝ) := by exact_mod_cast hl
  have hu' : (primeMenageCountBelow m : ℝ) ≤ 5 + (a:ℝ) * ((k:ℝ)+1) := by exact_mod_cast hu
  dsimp
  constructor
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) a)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a249394.main := by
  intro h1 h2 h3
  classical
  let A := fun p r : ℕ => ∑ i ∈ range p, (-1 : ℤ)^i *
        (((r+i).choose (2*i) + (r+i-1).choose (2*i) : ℕ) : ℤ) * (i.factorial : ℤ)
  let hit := fun n p : ℕ =>
      (p : ℤ) ∣ A p (n%p) + ((n/p : ℕ) : ℤ) * (A p (n%p+p) - A p (n%p))
  let R := fun t m : ℕ => (range m).filter fun n =>
    5 ≤ n ∧ Odd n ∧ ∀ p : ℕ, p.Prime → p^t ≤ n.factorial → ¬hit n p
  let D := fun m : ℕ => (R 4 m).filter fun n =>
    ∃ p : ℕ, p.Prime ∧ n.factorial < p^3 ∧ p^2 ≤ n.factorial ∧ hit n p
  have hh (n p : ℕ) (hn : 5 ≤ n) (hp : p.Prime) : hit n p ↔ p ∣ menageNumber n :=
    (local_dvd A (by intros; rfl) (by omega : 2 ≤ n) hp).symm
  have hs := sieve_counts hit hh R D (by intros; simp [R]) (by intros; exact mem_filter)
  change ∀ᶠ k : ℕ in atTop, k ≤ (R 3 (2^(2^k))).card at h1
  change ∃ a : ℕ, ∀ᶠ k : ℕ in atTop, (R 4 (2^(2^k))).card ≤ a*k at h2
  change ∃ b : ℕ, ∀ᶠ k : ℕ in atTop, (b+1) * (D (2^(2^k))).card ≤ b*k at h3
  obtain ⟨a,ha⟩ := h2
  obtain ⟨b,hb⟩ := h3
  apply from_endpoints a b
  filter_upwards [h1, ha, hb] with k hl hu hd
  obtain ⟨hL,hU⟩ := hs (2^(2^k))
  refine ⟨?_, hU.trans (Nat.add_le_add_left hu _)⟩
  have h := Nat.mul_le_mul_left (b+1) (hl.trans hL)
  rw [mul_add] at h
  nlinarith

end OMA.R_oeis_a249394_R1
