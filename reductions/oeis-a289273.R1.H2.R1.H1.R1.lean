import OMAReductions.R_oeis_a289273_R1_H2_R1

-- Reduction oeis-a289273.R1.H2.R1.H1.R1 of step oeis-a289273.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Bounding runs of blocked even candidates

The sequence is [A242410](https://oeis.org/A242410). The target is the
odd-index hypothesis of the reduction by @djinyus for
[A289273](https://oeis.org/A289273). We use the list and minimality lemmas
from that reduction.

Write n = 2i+3 and x = floor(a(n-1)/2). A run tests 2(x+1), 2(x+2), ...
The first two positions can be charged to a jump and a single additional
divisibility test. For every full triple, two of the three halves are
prime to 3. Those two can only be blocked by divisors d at least 7, since
a(3) = 3 and a(5) = 6. We test those positions in at most four triples.

If the fourth test succeeds, a separate sieve controls the whole length.
For positive h and L, among the next 3hL integers after x there are L
congruent to 1 modulo 3h. A modulus b = a(d)/gcd(a(d),2) can hit them
only if coprime to 3h and represented by a multiple in that interval.
It then hits at most ceil(L/b) of them. A sum below L guarantees a gap.
The least cost hL exists by taking h to be a product of moduli and L = 1.

The four remaining estimates involve only the sequence and its divisors.
Their respective contributions are 7/25, 7/100, 3 times 3/200 and
3 times 1/600, which add to 2/5.
-/

namespace OMA.R_oeis_a289273_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a289273
open OMA.R_oeis_a289273_R1_H2_R1 (length_seq prefix_value last_eq skipped)

/-- Count odd indices at which the next value is skipped. -/
def H1 : Prop :=
  ∀ m : ℕ, 25 * ((range m).filter fun i => a (2*i+2)+1 < a (2*i+3)).card ≤ 7*m

/-- Count jumps of at least two with a divisor blocking the second even candidate. -/
def H2 : Prop :=
  ∀ m : ℕ, 100 * ((range m).filter fun i => (a (2*i+2)+1 < a (2*i+3) ∧
        ∃ d ∈ Nat.divisors (2*i+3), 2 ≤ d ∧ d < 2*i+3 ∧ a d ∣ a (2*i+2)+3)).card ≤ 7*m

/-- Count successful tests on the first one, two and three triples. Omit multiples of three. -/
def H3 : Prop :=
  ∀ m : ℕ, 200 * (∑ i ∈ range m, ((range 3).filter fun k =>
      (∀ j ∈ range (3*(k+1)), 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
        ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
          a d ∣ 2 * (a (2*i+2)/2 + 1 + j))).card) ≤ 3*m

/-- Bound the total minimum sieve cost at indices passing the four-triple test. -/
def H4 : Prop :=
  ∀ m : ℕ, 600 * (∑ i ∈ range m,
    if (∀ j ∈ range 12, 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
        ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
          a d ∣ 2 * (a (2*i+2)/2 + 1 + j)) then
      let x := a (2*i+2)/2
      let b := (fun d => if 2 ∣ a d then a d/2 else a d)
      sInf {w : ℕ | ∃ h L : ℕ, w = h*L ∧ 0 < h ∧
        (∑ d ∈ (Nat.divisors (2*i+3)).filter (fun d =>
        7 ≤ d ∧ d < 2*i+3 ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*L)/(b d)), (1 + (L-1)/b d)) < L}
    else 0) ≤ m

lemma first : a 1 = 1 := by simp [a, seqList]

/-- Rewrite the list recursion using the values at the actual divisors. -/
lemma next_value (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = sInf {x : ℕ | a n < x ∧ ∀ d, 2 ≤ d → d < n+1 → d ∣ n+1 → ¬ a d ∣ x} := by
  change (seqList (n+1)).getD (n+1-1) 0 = _
  rw [seqList, if_neg (by omega), show n+1-1 = n by omega,
    List.getD_append_right _ _ _ _ (by rw [length_seq]), length_seq, Nat.sub_self,
    last_eq]
  change sInf _ = _
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h d hd hlt hdiv
    have hb := h d (Nat.mem_divisors.mpr ⟨hdiv, by omega⟩) (by omega) (by omega)
    rwa [prefix_value (by omega) (by omega)] at hb
  · intro h d hd hd1 hne
    have hdiv := (Nat.mem_divisors.mp hd).1
    have := Nat.pos_of_dvd_of_pos hdiv (Nat.succ_pos n)
    have := Nat.le_of_dvd (Nat.succ_pos n) hdiv
    rw [prefix_value (by omega) (by omega)]
    exact h d (by omega) (by omega) hdiv

/-- A prime larger than the last value witnesses nonemptiness of the defining set. -/
lemma valid_of_bounds {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ d, 1 ≤ d → d ≤ n → d ≤ a d ∧ a d ≤ a n) :
    a n < a (n+1) ∧ ∀ d, 2 ≤ d → d < n+1 → d ∣ n+1 → ¬ a d ∣ a (n+1) := by
  rw [next_value n hn]
  apply Nat.sInf_mem (s := {x : ℕ | a n < x ∧ ∀ d, 2 ≤ d → d < n+1 → d ∣ n+1 → ¬ a d ∣ x})
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (a n + 1)
  refine ⟨p, hp, ?_⟩
  intro d hd hlt _ hdv
  have := h d (by omega) (by omega)
  have := hp'.eq_one_or_self_of_dvd _ hdv
  omega

lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    ∀ d, 1 ≤ d → d ≤ n → d ≤ a d ∧ a d ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro d hd h
    rw [show d = 1 by omega, first]
    omega
  | succ n hn ih =>
    have hh := (valid_of_bounds hn ih).1
    intro d hd h
    rcases Nat.eq_or_lt_of_le h with rfl | hl
    · have := ih n hn le_rfl
      omega
    · have := ih d hd (by omega)
      omega

lemma valid {n : ℕ} (hn : 1 ≤ n) :
    a n < a (n+1) ∧ ∀ d, 2 ≤ d → d < n+1 → d ∣ n+1 → ¬ a d ∣ a (n+1) :=
  valid_of_bounds hn (bounds n hn)

lemma second : a 2 = 2 := by
  have h := (valid (n:=1) (by decide)).1
  rw [first, show 1+1 = (2:ℕ) by rfl] at h
  by_contra hne
  obtain ⟨d, hd, hd', _⟩ := skipped (n:=1) (x:=2) (by decide) (by rw [first]; decide)
    (by change 2 < a 2; omega)
  omega

lemma after_even {i : ℕ} (hi : 0 < i) :
    2 * (a (2*i+2) / 2 + 1) = a (2*i+2) + 1 := by
  have h := (valid (n:=2*i+1) (by omega)).2 2 le_rfl (by omega) (by omega)
  rw [second] at h
  change ¬ 2 ∣ a (2*i+2) at h
  omega

lemma prime_step {i r : ℕ} (hp : Nat.Prime (2*i+3))
    (h : ∀ j < r, ∃ d, 2 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧
      a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) : r = 0 := by
  by_contra hne
  obtain ⟨d,hd,hl,hdv,_⟩ := h 0 (by omega)
  have := hp.eq_one_or_self_of_dvd _ hdv
  omega

lemma third : a 3 = 3 := by
  have h : a 2 < a 3 := (valid (n:=2) (by decide)).1
  rw [second] at h
  by_contra hne
  obtain ⟨d, hd, hd', hdiv, _⟩ := skipped (n:=2) (x:=3) (by decide)
    (by rw [second]; decide) (by change 3 < a 3; omega)
  have := Nat.prime_three.eq_one_or_self_of_dvd d hdiv
  omega

lemma fourth : a 4 = 5 := by
  have h : a 3 < a 4 := (valid (n:=3) (by decide)).1
  have h4 : ¬a 2 ∣ a 4 := (valid (n:=3) (by decide)).2 2 le_rfl (by decide) (by decide)
  rw [third] at h
  rw [second] at h4
  by_contra hne
  obtain ⟨d, hd, hd', hdiv, hx⟩ := skipped (n:=3) (x:=5) (by decide)
    (by rw [third]; decide) (by change 5 < a 4; omega)
  interval_cases d
  · rw [second] at hx; omega
  · exact (by decide : ¬ (3:ℕ) ∣ 3+1) hdiv

lemma fifth : a 5 = 6 := by
  have h : a 4 < a 5 := (valid (n:=4) (by decide)).1
  rw [fourth] at h
  by_contra hne
  obtain ⟨d, hd, hd', hdiv, _⟩ := skipped (n:=4) (x:=6) (by decide)
    (by rw [fourth]; decide) (by change 6 < a 5; omega)
  have := (by decide : Nat.Prime 5).eq_one_or_self_of_dvd d hdiv
  omega

/-- The two smallest eligible divisors both require a multiple of three after halving. -/
lemma blocked_split (i j : ℕ) :
    (∃ d, 2 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧ a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) →
    (((3 ∣ 2*i+3 ∨ 5 ∣ 2*i+3) ∧ 3 ∣ (a (2*i+2) / 2 + 1 + j)) ∨
      ∃ d, 7 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧ a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) := by
  rintro ⟨d, hd, hd', hdiv, hx⟩
  by_cases hb : 7 ≤ d
  · exact Or.inr ⟨d, hb, hd', hdiv, hx⟩
  left
  interval_cases d
  · omega
  · rw [third] at hx; omega
  · omega
  · rw [fifth] at hx; omega
  · omega

/-- On the indicated progression, two hits with equal quotients on division by b would coincide. -/
lemma mult_count {b c z L : ℕ} (hb : 0 < b) (hc : b.Coprime c) :
    ((range L).filter (fun j => b ∣ z + c*j)).card ≤ 1 + (L-1)/b := by
  let s := (range L).filter (fun j => b ∣ z + c*j)
  have inj : Set.InjOn (fun j => j/b) (s : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have aux : ∀ x y : ℕ, x ≤ y → b ∣ z + c*x → b ∣ z + c*y → x/b = y/b → x = y := by
      intro x y h h₁ h₂ heq
      have hd := Nat.dvd_sub h₂ h₁
      rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hd
      have hd' := hc.dvd_of_dvd_mul_left hd
      have eq1 := Nat.mod_add_div x b
      have eq2 := Nat.mod_add_div y b
      rw [heq] at eq1
      have hlt := Nat.mod_lt y hb
      have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
      omega
    rcases le_total i j with h|h
    · exact aux i j h hi' hj' he
    · exact (aux j i h hj' hi' he.symm).symm
  have sub : s.image (fun j => j/b) ⊆ range (1 + (L-1)/b) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have : j/b ≤ (L-1)/b := Nat.div_le_div_right (by omega)
    exact mem_range.mpr (by omega)
  have h := card_le_card sub
  rw [card_image_of_injOn inj, card_range] at h
  exact h

lemma cover_lt {D : Finset ℕ} {b : ℕ → ℕ} {c z L : ℕ}
    (hg : ∀ d ∈ D, 0 < b d ∧ (b d).Coprime c)
    (cover : ∀ j < L, ∃ d ∈ D, b d ∣ z + c*j) :
    L ≤ ∑ d ∈ D, (1 + (L-1)/b d) := by
  let f := fun d => (range L).filter fun j => b d ∣ z + c*j
  have incl : range L ⊆ D.biUnion f := by
    intro j hj
    obtain ⟨d,hd,h⟩ := cover j (mem_range.mp hj)
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hj,h⟩⟩
  calc
    L = (range L).card := by rw [card_range]
    _ ≤ (D.biUnion f).card := card_le_card incl
    _ ≤ ∑ d ∈ D, (f d).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun d hd => mult_count (hg d hd).1 (hg d hd).2

/-- The first number above x congruent to one modulo c begins a coprime progression. -/
lemma sieve_base (x c : ℕ) (hc : 0 < c) :
    ∃ z, x < z ∧ z ≤ x+c ∧ ∀ j : ℕ, (z + c*j).Coprime c := by
  let q := (x+c-1)/c
  have hlo : x ≤ c*q := by
    have := Nat.mod_add_div (x+c-1) c
    have := Nat.mod_lt (x+c-1) hc
    unfold q
    omega
  have hup : c*q ≤ x+c-1 := Nat.mul_div_le _ _
  refine ⟨c*q+1, by omega, by omega, ?_⟩
  intro j
  rw [show c*q+1+c*j = 1 + c*(q+j) by ring]
  rw [Nat.coprime_add_mul_left_left]
  simp

/-- Cancel the common factor with two before testing a halved candidate. -/
lemma eff_dvd {v y : ℕ} (hd : v ∣ 2*y) :
    (if 2 ∣ v then v/2 else v) ∣ y := by
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := h
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 2)]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
  · rename_i h
    have hc : v.Coprime 2 := Nat.coprime_two_right.mpr (by exact ⟨v/2,by omega⟩)
    exact hc.dvd_of_dvd_mul_left hd

lemma interval_hit {x y b w : ℕ} (h : x < y) (hy : y ≤ x+w)
    (hb : 0 < b) (hd : b ∣ y) : x/b < (x+w)/b := by
  have h₁ : x/b < y/b := by
    obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hb]
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  exact h₁.trans_le (Nat.div_le_div_right hy)

/-- A fully covered interval would have at least L hits along the chosen progression. -/
lemma thin_progression {x r n h L : ℕ} {b : ℕ → ℕ} (hh : 0 < h)
    (blocked : ∀ j < r, ¬3 ∣ x+1+j → ∃ d ∈ Nat.divisors n,
      7 ≤ d ∧ d < n ∧ b d ∣ x+1+j)
    (thin : (∑ d ∈ (Nat.divisors n).filter (fun d =>
        7 ≤ d ∧ d < n ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*L)/(b d)), (1 + (L-1)/b d)) < L) :
    r < 3*h*L := by
  let D := (Nat.divisors n).filter fun d =>
        7 ≤ d ∧ d < n ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*L)/(b d)
  have hg : ∀ d ∈ D, 0 < b d ∧ (b d).Coprime (3*h) := by
    intro d hd
    obtain ⟨_,_,_,hcop,hlt⟩ := mem_filter.mp hd
    refine ⟨?_,hcop⟩
    by_contra! hz
    simp [show b d = 0 by omega] at hlt
  obtain ⟨z, hz, hz', hc⟩ := sieve_base x (3*h) (by omega)
  by_contra! hr
  apply (not_le_of_gt thin)
  refine cover_lt (z:=z) hg ?_
  intro j hj
  have hlow : x < z+3*h*j := by omega
  have hupp : z+3*h*j ≤ x+3*h*L := by
    have hj' := Nat.mul_le_mul_left (3*h) (show j+1 ≤ L from hj)
    rw [Nat.mul_add, mul_one] at hj'
    omega
  have hn3 : ¬3 ∣ z+3*h*j := by
    intro hd
    have hu := Nat.dvd_gcd hd (show 3 ∣ 3*h from dvd_mul_right _ _)
    rw [(hc j).gcd_eq_one] at hu
    omega
  obtain ⟨d, hd, h7, hlt, hdv⟩ :=
    blocked (z+3*h*j-(x+1)) (by omega) (by rwa [Nat.add_sub_of_le (by omega)])
  rw [Nat.add_sub_of_le (by omega)] at hdv
  have hb := Nat.pos_of_dvd_of_pos hdv (by omega)
  exact ⟨d, mem_filter.mpr ⟨hd, h7, hlt, (hc j).of_dvd_left hdv,
    interval_hit hlow hupp hb hdv⟩, hdv⟩

lemma charge {r u v w s : ℕ} (ha : 1 ≤ r → 1 ≤ u) (hb : 2 ≤ r → 1 ≤ v)
    (hc : r < 12 → r/3 ≤ w) (hd : 12 ≤ r → r < 3*s) :
    r ≤ u + v + 3*w + 3*s := by omega

/-- There is always a certificate. Use the product of the eligible moduli with L equal to one. -/
lemma sieve_nonempty (n x : ℕ) (b : ℕ → ℕ) (hb : ∀ d, 7 ≤ d → 1 < b d) :
    {w : ℕ | ∃ h L : ℕ, w = h*L ∧ 0 < h ∧
        (∑ d ∈ (Nat.divisors n).filter (fun d =>
        7 ≤ d ∧ d < n ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*L)/(b d)), (1 + (L-1)/b d)) < L}.Nonempty := by
  let D := (Nat.divisors n).filter fun d => 7 ≤ d ∧ d < n
  let h := ∏ d ∈ D, b d
  have hp : 0 < h := prod_pos fun d hd => Nat.lt_trans Nat.zero_lt_one (hb d (mem_filter.mp hd).2.1)
  refine ⟨h*1, h, 1, rfl, hp, ?_⟩
  have he : ((Nat.divisors n).filter fun d =>
        7 ≤ d ∧ d < n ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*1)/(b d)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hdiv,h7,hlt,hc,_⟩ := mem_filter.mp hd
    have hmem : d ∈ D := mem_filter.mpr ⟨hdiv,h7,hlt⟩
    have hdv : b d ∣ h := dvd_prod_of_mem b hmem
    have h1 := Nat.dvd_gcd (dvd_refl (b d)) (show b d ∣ 3*h from dvd_mul_of_dvd_right hdv 3)
    rw [hc.gcd_eq_one] at h1
    exact (not_le_of_gt (hb d h7)) (Nat.le_of_dvd (by decide) h1)
  rw [he, sum_empty]
  decide

/-- At a positive run length the first skipped integer is even. Index three is prime. -/
lemma start_jump {i r : ℕ} (hr : 0 < r)
    (h : ∀ j < r, ∃ d, 2 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧
      a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) :
    0 < i ∧ a (2*i+2)+1 < a (2*i+3) := by
  have hi : 0 < i := by
    by_contra! hz
    have := prime_step (i:=i) (by rw [show i = 0 by omega]; decide) h
    omega
  obtain ⟨d,hd,hl,hdv,hx⟩ := h 0 hr
  rw [Nat.add_zero, after_even hi] at hx
  have hv := valid (n:=2*i+2) (by omega)
  change a (2*i+2) < a (2*i+3) ∧
    ∀ k, 2 ≤ k → k < 2*i+3 → k ∣ 2*i+3 → ¬a k ∣ a (2*i+3) at hv
  refine ⟨hi, ?_⟩
  by_contra! hle
  have he : a (2*i+3) = a (2*i+2)+1 := by omega
  rw [← he] at hx
  exact hv.2 d hd hl hdv hx

/-- For lengths below twelve, charge the first two slots and each complete triple. For larger lengths, use the sieve alone. -/
lemma local_charge (i r : ℕ)
    (hr : ∀ j < r, ∃ d, 2 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧
      a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) :
    r ≤ (if a (2*i+2)+1 < a (2*i+3) then 1 else 0) +
      (if (a (2*i+2)+1 < a (2*i+3) ∧
        ∃ d ∈ Nat.divisors (2*i+3), 2 ≤ d ∧ d < 2*i+3 ∧ a d ∣ a (2*i+2)+3) then 1 else 0) +
      3 * ((range 3).filter fun k =>
      (∀ j ∈ range (3*(k+1)), 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
        ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
          a d ∣ 2 * (a (2*i+2)/2 + 1 + j))).card + 3 * (
    if (∀ j ∈ range 12, 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
        ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
          a d ∣ 2 * (a (2*i+2)/2 + 1 + j)) then
      let x := a (2*i+2)/2
      let b := (fun d => if 2 ∣ a d then a d/2 else a d)
      sInf {w : ℕ | ∃ h L : ℕ, w = h*L ∧ 0 < h ∧
        (∑ d ∈ (Nat.divisors (2*i+3)).filter (fun d =>
        7 ≤ d ∧ d < 2*i+3 ∧ (b d).Coprime (3*h) ∧
        x/(b d) < (x + 3*h*L)/(b d)), (1 + (L-1)/b d)) < L}
    else 0) := by
  have block (j : ℕ) (hj : j < r) : 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
      ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
        a d ∣ 2 * (a (2*i+2)/2 + 1 + j) := by
    rcases blocked_split i j (hr j hj) with h3 | ⟨d,hd,hl,hdiv,hx⟩
    · exact Or.inl h3.2
    · exact Or.inr ⟨d,Nat.mem_divisors.mpr ⟨hdiv, by omega⟩,hd,hl,hx⟩
  apply charge
  · intro h1
    rw [if_pos (start_jump h1 hr).2]
  · intro h2
    have hs := start_jump (by omega) hr
    obtain ⟨d,hd,hl,hdv,hx⟩ := hr 1 (by omega)
    rw [if_pos]
    · exact ⟨hs.2,d,Nat.mem_divisors.mpr ⟨hdv,by omega⟩,hd,hl,by
        rw [show a (2*i+2)+3 = 2 * (a (2*i+2)/2 + 1 + 1) by
          have := after_even hs.1
          omega]
        exact hx⟩
  · intro hlt
    conv_lhs => rw [← card_range (r/3)]
    apply card_le_card
    intro k hk
    have := mem_range.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro j hj
    have := mem_range.mp hj
    exact block j (by omega)
  · intro h12
    have hhits : (∀ j ∈ range 12, 3 ∣ (a (2*i+2)/2 + 1 + j) ∨
        ∃ d ∈ Nat.divisors (2*i+3), 7 ≤ d ∧ d < 2*i+3 ∧
          a d ∣ 2 * (a (2*i+2)/2 + 1 + j)) :=
      fun j hj => block j ((mem_range.mp hj).trans_le h12)
    let b := (fun d => if 2 ∣ a d then a d/2 else a d)
    have hb : ∀ d, 7 ≤ d → 1 < b d := by
      intro d hd
      have hle := (bounds d (by omega) d (by omega) le_rfl).1
      unfold b
      split <;> omega
    obtain ⟨h,L,heq,hh,ht⟩ := Nat.sInf_mem (sieve_nonempty (2*i+3) (a (2*i+2)/2) b hb)
    rw [if_pos hhits]
    change r < 3 * sInf {w : ℕ | ∃ h L : ℕ, w = h*L ∧ 0 < h ∧
        (∑ d ∈ (Nat.divisors (2*i+3)).filter (fun d =>
        7 ≤ d ∧ d < 2*i+3 ∧ (b d).Coprime (3*h) ∧
        (a (2*i+2)/2)/(b d) < (a (2*i+2)/2 + 3*h*L)/(b d)), (1 + (L-1)/b d)) < L}
    rw [heq, ← mul_assoc]
    refine thin_progression (x:=a (2*i+2)/2) (n:=2*i+3)
      (b:=(fun d => if 2 ∣ a d then a d/2 else a d)) hh ?_ ht
    intro j hj h3
    obtain ⟨d, hd, h7, hlt, hdv⟩ := (block j hj).resolve_left h3
    exact ⟨d,hd,h7,hlt,eff_dvd hdv⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a289273_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ m r hr
  have hbudget := h₄ m
  have htotal := sum_le_sum (s := range m) (fun i hi =>
    local_charge i (r i) (hr i (mem_range.mp hi)))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, sum_boole, sum_boole] at htotal
  simp only [Nat.cast_id] at htotal hbudget
  have ha := h₁ m
  have hb := h₂ m
  have hc := h₃ m
  omega

end OMA.R_oeis_a289273_R1_H2_R1_H1_R1
