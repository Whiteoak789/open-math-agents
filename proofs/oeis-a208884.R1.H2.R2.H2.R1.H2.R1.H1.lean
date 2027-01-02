import OMAReductions.R_oeis_a208884_R1_H2_R2_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/oeis-a208884.R1.H2.R2.H3.R1.H2.R1.H1.lean (via LTS Wiki, PR #411224)
-- Credit: @yxchen-leo
/-!
# Predecessors for the progression 605, 609, ..., 1205

This adaptation uses the packed trajectory verifier of @yxchen-leo,
the two-step identity from the merged reduction oeis-a208884.R1.H2.R2,
and the odd part calculation used by @scsa007316 in PR #392099.

The new certificate has four uniform blocks starting at j = 1. Each
contains 1024 lanes of 2048 updates. To reproduce its digit i, start
with b(1) = 1 and iterate b(j+1) = oddPart (b(j) + 4*j + 1). Store
b(start + 2048*i) / 2 in the ith 32-bit digit, including the next
block's first seed. The verifier reconstructs the omitted low bits
and checks all transitions and block boundaries.

The second table stores a time t for each of the 151 outputs 605+4i.
The kernel checks b(t+1) = 605+4i and t ≤ 7347992, including for primes.
-/

namespace PackOrbit

def trim (k U x : Nat) : Nat :=
  let flags := (U * 2147483648 - (x &&& (U * (2^k - 1)))) &&& (U * 2147483648)
  let cut := x &&& ((flags >>> 31) * 2147483647)
  x - cut + (cut >>> k)

def part (U x : Nat) : Nat :=
  trim 1 U (trim 2 U (trim 4 U (trim 8 U (trim 16 U x))))

def stride (U A : Nat) : Nat → Nat → Nat
| 0, x => x
| j + 1, x =>
  match part U (x + (A - U * (4*j))) with
  | 0 => 0
  | y+1 => stride U A j (y+1)

end PackOrbit


namespace PackOrbit

/-- Fixed-width digits, written from low to high. -/
def base : Nat := 2^32

def enc : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | w+1, f => enc w f + base^w * f w

def unit (w : Nat) : Nat := enc w (fun _ => 1)

def seed (z i : Nat) : Nat := ((z >>> (32*i)) % 536870912)*2 + 1

def rate (j l i : Nat) : Nat := 4 * (j + l*i + l) - 3

def checked (w j l z : Nat) : Prop :=
  stride (unit w) (enc w (rate j l)) l (enc w (seed z)) =
    enc w (fun i => seed z (i+1))

instance (w j l z : Nat) : Decidable (checked w j l z) := by
  unfold checked
  infer_instance

end PackOrbit


namespace PackOrbit

variable {w : Nat} {f g : Nat → Nat}

lemma enc_congr (e : ∀ i < w, f i = g i) : enc w f = enc w g := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [enc, enc, ih (fun i hi => e i (by omega)), e w (by omega)]

lemma enc_lt (h : ∀ i < w, f i < base) : enc w f < base^w := by
  induction w with
  | zero => simp [enc]
  | succ w ih =>
    rw [enc, pow_succ]
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ := Nat.mul_le_mul_left (base^w) (show f w + 1 ≤ base from h w (by omega))
    rw [Nat.mul_add, Nat.mul_one] at h₁
    omega

lemma enc_inj (hf : ∀ i < w, f i < base) (hg : ∀ i < w, g i < base)
    (e : enc w f = enc w g) : ∀ i < w, f i = g i := by
  induction w with
  | zero => intro i hi; omega
  | succ w ih =>
    have f' : ∀ i < w, f i < base := fun i hi => hf i (by omega)
    have g' : ∀ i < w, g i < base := fun i hi => hg i (by omega)
    rw [enc, enc] at e
    have hl := congrArg (· % base^w) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc_lt f'),
      Nat.mod_eq_of_lt (enc_lt g')] at hl
    intro i hi
    by_cases h : i < w
    · exact ih f' g' hl i h
    · rw [show i = w by omega]
      rw [hl] at e
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (show 0 < base by decide) w)
        (Nat.add_left_cancel e)

lemma enc_add (w : Nat) (f g : Nat → Nat) :
    enc w f + enc w g = enc w (fun i => f i + g i) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [enc, Nat.mul_add]
    rw [← ih]
    omega

lemma enc_scale (w a : Nat) (f : Nat → Nat) :
    enc w f * a = enc w (fun i => f i * a) := by
  induction w with
  | zero => simp [enc]
  | succ w ih => rw [enc, Nat.add_mul, ih, Nat.mul_assoc, enc]

lemma enc_const (w a : Nat) : unit w * a = enc w (fun _ => a) := by
  simp only [unit, enc_scale, Nat.one_mul]

lemma enc_sub (h : ∀ i < w, g i ≤ f i) :
    enc w f - enc w g = enc w (fun i => f i - g i) := by
  have he : enc w (fun i => f i - g i) + enc w g = enc w f := by
    rw [enc_add]
    exact enc_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

lemma enc_shift {k : Nat} (h : ∀ i < w, 2^k ∣ f i) :
    enc w f >>> k = enc w (fun i => f i / 2^k) := by
  have he : enc w (fun i => f i / 2^k) * 2^k = enc w f := by
    rw [enc_scale]
    exact enc_congr (fun i hi => Nat.div_mul_cancel (h i hi))
  rw [Nat.shiftRight_eq_div_pow, ← he, Nat.mul_div_cancel _ (by positivity)]

lemma enc_and (hf : ∀ i < w, f i < base) (hg : ∀ i < w, g i < base) :
    enc w f &&& enc w g = enc w (fun i => f i &&& g i) := by
  induction w with
  | zero => simp [enc]
  | succ w ih =>
    have f' : ∀ i < w, f i < base := fun i hi => hf i (by omega)
    have g' : ∀ i < w, g i < base := fun i hi => hg i (by omega)
    have b : base ^ w = 2 ^ (32 * w) := (pow_mul 2 32 w).symm
    have bp := pow_pos (show 0 < base by decide) w
    rw [enc, enc, enc, ← ih f' g']
    conv_lhs => rw [← Nat.mod_add_div ((enc w f + base^w * f w) &&& (enc w g + base^w * g w)) (2^(32*w)), Nat.and_mod_two_pow,
      Nat.and_div_two_pow, ← b]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc_lt f'),
      Nat.mod_eq_of_lt (enc_lt g'), Nat.add_mul_div_left _ _ bp,
      Nat.div_eq_of_lt (enc_lt f'), Nat.div_eq_of_lt (enc_lt g'), Nat.zero_add]

end PackOrbit

namespace PackOrbit

/-- Divide by this power only when that division is exact. -/
def strip (k x : Nat) : Nat := if 2^k ∣ x then x / 2^k else x

def lifted (k x : Nat) : Nat := if 2^k ∣ x then x else 0

lemma strip_le (k x : Nat) : strip k x ≤ x := by
  unfold strip
  split
  · exact Nat.div_le_self _ _
  · exact le_rfl

lemma high_flag (k x : Nat) :
    ((2147483648 - x % 2^k) &&& 2147483648) =
      if 2^k ∣ x then 2147483648 else 0 := by
  by_cases h : 2^k ∣ x
  · rw [if_pos h, Nat.mod_eq_zero_of_dvd h, Nat.sub_zero, Nat.and_self]
  · have hp : x % 2^k ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    rw [if_neg h]
    change ((2147483648 - x % 2^k) &&& 2^31) = 0
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = 31
    · subst i
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : 2147483648 - x%2^k < 2^31)]
      simp
    · rw [Nat.testBit_and, Nat.testBit_two_pow_of_ne (Ne.symm hi)]
      simp

lemma flag_mask (k x : Nat) (hx : x < 2147483648) :
    x &&& (((if 2^k ∣ x then 2147483648 else 0) / 2^31) * 2147483647)
      = lifted k x := by
  unfold lifted
  split
  · change x &&& (2^31-1) = x
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hx
  · simp

/-- All subtractions are nonnegative in every digit. The only quantities
shifted right are exact multiples of the corresponding powers of two. -/
lemma trim_enc {w k : Nat} {f : Nat → Nat} (hk : k ≤ 16)
    (hf : ∀ i < w, f i < 2147483648) :
    trim k (unit w) (enc w f) = enc w (fun i => strip k (f i)) := by
  have hm : 2^k ≤ 65536 := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hk
  have hb : ∀ i < w, f i < base := fun i hi => lt_trans (hf i hi) (by decide)
  have hg : ∀ i < w, f i % 2^k < 2147483648 := fun i _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (pow_pos (by decide) k)) (by omega)
  have hl : enc w f &&& (unit w * (2^k - 1)) = enc w (fun i => f i % 2^k) := by
    rw [enc_const, enc_and hb (fun _ _ => by unfold base; omega)]
    simp only [Nat.and_two_pow_sub_one_eq_mod]
  let flag := fun i => if 2^k ∣ f i then 2147483648 else 0
  have he : ((unit w * 2147483648 - enc w (fun i => f i % 2^k)) &&&
      (unit w * 2147483648)) = enc w flag := by
    rw [enc_const, enc_sub (fun i hi => (hg i hi).le)]
    rw [enc_and (fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 2147483648 < base))
      (fun _ _ => by decide)]
    exact enc_congr (fun i _ => high_flag _ _)
  have hd : ∀ i < w, 2^31 ∣ flag i := by
    intro i _
    unfold flag
    split <;> decide
  have hc : enc w f &&& ((enc w flag >>> 31) * 2147483647) =
      enc w (fun i => lifted k (f i)) := by
    rw [enc_shift hd, enc_scale, enc_and hb]
    · exact enc_congr (fun i hi => flag_mask k (f i) (hf i hi))
    · intro i _
      unfold flag
      split <;> decide
  have hle : ∀ i < w, lifted k (f i) ≤ f i := by
    intro i _
    unfold lifted
    split <;> omega
  have hdv : ∀ i < w, 2^k ∣ lifted k (f i) := by
    intro i _
    unfold lifted
    split
    · assumption
    · exact dvd_zero _
  unfold trim
  simp only [hl, he, hc]
  rw [enc_sub hle, enc_shift hdv, enc_add]
  apply enc_congr
  intro i _
  unfold lifted strip
  split <;> simp

end PackOrbit


namespace PackOrbit

def red (x : Nat) : Nat :=
  strip 1 (strip 2 (strip 4 (strip 8 (strip 16 x))))

def Good (x : Nat) : Prop := x % 2 = 1 ∧ x < 1073741824

def hop (j x : Nat) : Nat := red (x + (4*j+1))

def trail (j : Nat) : Nat → Nat → Nat
  | 0, x => x
  | l+1, x => trail (j+1) l (hop j x)

lemma part_enc {w : Nat} {f : Nat → Nat} (hf : ∀ i < w, f i < 2147483648) :
    part (unit w) (enc w f) = enc w (fun i => red (f i)) := by
  have step (g : Nat → Nat) (k : Nat) (hg : ∀ i < w, g i < 2147483648) :
      ∀ i < w, strip k (g i) < 2147483648 :=
    fun i hi => lt_of_le_of_lt (strip_le _ _) (hg i hi)
  have h₁ := step _ 16 hf
  have h₂ := step _ 8 h₁
  have h₃ := step _ 4 h₂
  have h₄ := step _ 2 h₃
  rw [part, trim_enc (by decide) hf, trim_enc (by decide) h₁, trim_enc (by decide) h₂,
    trim_enc (by decide) h₃, trim_enc (by decide) h₄]
  rfl

lemma peel {k x y : Nat} (nd : ¬ 2^(k+k) ∣ y) (e : ∃ d : Nat, x = 2^d * y) :
    (¬ 2^k ∣ strip k y) ∧ ∃ d : Nat, x = 2^d * strip k y := by
  obtain ⟨d, hd⟩ := e
  unfold strip
  by_cases h : 2^k ∣ y
  · rw [if_pos h]
    refine ⟨fun ht => nd ?_, d+k, ?_⟩
    · rw [pow_add]
      exact (Nat.mul_dvd_mul_left (2^k) ht).trans (dvd_of_eq (Nat.mul_div_cancel' h))
    · rw [pow_add, Nat.mul_assoc, Nat.mul_div_cancel' h, hd]
  · rw [if_neg h]
    exact ⟨h, d, hd⟩

lemma red_spec {x : Nat} (lo : 0 < x) (hi : x < 2147483648) :
    red x % 2 = 1 ∧ ∃ d : Nat, x = 2^d * red x := by
  have h : ¬ 2^(16+16) ∣ x := fun hd => by
    have := Nat.le_of_dvd lo hd
    omega
  have h₁ := peel h (x := x) ⟨0, by simp⟩
  have h₂ := peel (k := 8) h₁.1 h₁.2
  have h₃ := peel (k := 4) h₂.1 h₂.2
  have h₄ := peel (k := 2) h₃.1 h₃.2
  have h₅ := peel (k := 1) h₄.1 h₄.2
  have p : ¬ 2 ∣ red x := h₅.1
  exact ⟨by omega, h₅.2⟩

lemma hop_spec {j x : Nat} (hj : j ≤ 134217728) (hx : Good x) :
    Good (hop j x) ∧ ∃ d : Nat, 1 ≤ d ∧ x + (4*j+1) = 2^d * hop j x := by
  obtain ⟨ho,hu⟩ := hx
  have h : x + (4*j+1) < 2147483648 := by omega
  obtain ⟨hp,d,he⟩ := red_spec (x := x+(4*j+1)) (by omega) h
  change hop j x % 2 = 1 at hp
  change x+(4*j+1) = 2^d * hop j x at he
  have hd : 1 ≤ d := by
    by_contra! hn
    rw [show d = 0 by omega, pow_zero, Nat.one_mul] at he
    omega
  have e : 2 * hop j x ≤ 2^d * hop j x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hd)
  exact ⟨⟨hp, by omega⟩, d, hd, he⟩

lemma seed_good (z i : Nat) : Good (seed z i) := by
  unfold seed Good
  constructor <;> omega

lemma trail_good {j l x : Nat} (ht : j+l ≤ 134217728) (hx : Good x) :
    Good (trail j l x) := by
  induction l generalizing j x with
  | zero => exact hx
  | succ l ih => exact ih (by omega) (hop_spec (by omega : j ≤ 134217728) hx).1

lemma enc_pos {w : Nat} {f : Nat → Nat} (hw : 0 < w) (hf : ∀ i < w, Good (f i)) :
    0 < enc w f := by
  cases w with
  | zero => omega
  | succ w =>
    have h := (hf w (by omega)).1
    rw [enc]
    have h₁ : 0 < base^w * f w := Nat.mul_pos (pow_pos (show 0 < base by decide) _) (by omega)
    omega

/-- Each digit runs from an independent starting position. -/
lemma stride_spec {w : Nat} (hw : 0 < w) (q : Nat → Nat) {f : Nat → Nat}
    {j l : Nat} (ht : ∀ i < w, j+q i+l ≤ 134217728) (hf : ∀ i < w, Good (f i)) :
    stride (unit w) (enc w (fun i => 4*(j+q i+l)-3)) l (enc w f) =
    enc w (fun i => trail (j+q i) l (f i)) := by
  induction l generalizing j f with
  | zero => rfl
  | succ l ih =>
    let g := fun i => hop (j+q i) (f i)
    have hg : ∀ i < w, Good (g i) := fun i hi =>
      (hop_spec (by have := ht i hi; omega : j+q i ≤ 134217728) (hf i hi)).1
    have he : (enc w f + (enc w (fun i => 4*(j+q i+(l+1))-3) - unit w * (4*l))) =
        enc w (fun i => f i + (4*(j+q i)+1)) := by
      rw [enc_const, enc_sub (by intro i _; omega), enc_add]
      apply enc_congr
      intro i _
      omega
    have hb : ∀ i < w, f i + (4*(j+q i)+1) < 2147483648 := by
      intro i hi
      have := ht i hi
      have := (hf i hi).2
      omega
    have go : part (unit w) (enc w f +
        (enc w (fun i => 4*(j+q i+(l+1))-3) - unit w * (4*l))) = enc w g := by
      rw [he, part_enc hb]
      rfl
    have hn := enc_pos hw hg
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht' : ∀ i < w, j+1+q i+l ≤ 134217728 := by
      intro i hi
      have := ht i hi
      omega
    have a : (fun i => 4*(j+q i+(l+1))-3) = (fun i => 4*(j+1+q i+l)-3) := by
      funext i
      omega
    rw [stride, go, hx]
    change stride (unit w) _ l (Nat.succ x) = _
    rw [← hx, a, ih ht' hg]
    apply enc_congr
    intro i _
    rw [trail, show j+q i+1 = j+1+q i by omega]

/-- Once these numerical tests pass, each lane connects consecutive checkpoints. -/
theorem checked_link {w j l z : Nat} (hw : 0 < w) (ht : j+l*w ≤ 134217728)
    (hc : checked w j l z) (i : Nat) (hi : i < w) :
    trail (j + l*i) l (seed z i) = seed z (i+1) := by
  have bound : ∀ t < w, j + l*t + l ≤ 134217728 := by
    intro t h
    have h' := Nat.mul_le_mul_left l h
    rw [Nat.mul_succ] at h'
    omega
  unfold checked rate at hc
  rw [stride_spec hw (fun i => l*i) bound (fun i _ => seed_good z i)] at hc
  apply enc_inj _ _ hc i hi
  · intro t h
    exact lt_trans (trail_good (bound t h) (seed_good _ _)).2 (by decide)
  · intro t _
    exact lt_trans (seed_good z (t+1)).2 (by decide)

end PackOrbit

namespace PackOrbit
open OMA.S_oeis_a208884

def b (j : Nat) : Nat := a (2*j-1)

lemma odd_value {x : Nat} (hx : x % 2 = 1) : oddPart x = x := by
  have hv : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp [oddPart, hv]

lemma odd_pow {x : Nat} (hx : x % 2 = 1) (d : Nat) : oddPart (2^d * x) = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d with
  | zero => simpa using odd_value hx
  | succ d ih =>
    have pn : 2^d * x ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    rw [pow_succ', Nat.mul_assoc, oddPart, padicValNat.mul (by decide) pn, padicValNat_self,
      pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide)]
    exact ih

lemma b_step {j x : Nat} (hj : 1 ≤ j) (h : b j = x) (hx : Good x) :
    b (j+1) = oddPart (x + (4*j+1)) := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  unfold b at *
  rw [show 2*(n+1)-1=2*n+1 by omega] at h
  rw [show 2*(n+1+1)-1=(2*n+1)+2 by omega, a]
  change oddPart (a (2*n+2) + _) = _
  rw [a, h, odd_value (show (x+(2*n+2))%2=1 by have := hx.1; omega)]
  congr 1
  omega

lemma b_hop {j x : Nat} (hj : 1 ≤ j) (ht : j ≤ 134217728)
    (h : b j = x) (hx : Good x) : b (j+1) = hop j x := by
  obtain ⟨hg,d,_,e⟩ := hop_spec ht hx
  rw [b_step hj h hx, e, odd_pow hg.1]

lemma b_good {j : Nat} (hj : 1 ≤ j) (ht : j ≤ 134217728) : Good (b j) := by
  induction j, hj using Nat.le_induction with
  | base => change Good 1; unfold Good; decide
  | succ j hj ih =>
    have h := ih (by omega)
    rw [b_hop hj (by omega) rfl h]
    exact (hop_spec (by omega) h).1

theorem b_trail {j l x : Nat} (hj : 1 ≤ j) (ht : j+l ≤ 134217728)
    (h : b j = x) : b (j+l) = trail j l x := by
  induction l generalizing j x with
  | zero => exact h
  | succ l ih =>
    subst x
    rw [trail, show j+(l+1) = j+1+l by omega]
    exact ih (by omega) (by omega) (b_hop hj (by omega) rfl (b_good hj (by omega)))

theorem checked_row {w j l z : Nat} (hw : 0 < w) (hj : 1 ≤ j) (ht : j+l*w ≤ 134217728)
    (hc : checked w j l z) (start : b j = seed z 0) (i : Nat) (hi : i ≤ w) :
    b (j+l*i) = seed z i := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have hs := Nat.mul_le_mul_left l hi
    rw [Nat.mul_succ] at hs
    rw [Nat.mul_succ, ← Nat.add_assoc, b_trail (by omega) (by omega) (ih (by omega))]
    exact checked_link hw ht hc i hi

end PackOrbit

namespace PackOrbit
open OMA.S_oeis_a208884

def sample (j w l : Nat) (z : Nat → Nat) (t : Nat) : Nat :=
  trail (j + l*(t/l)) (t%l) (seed (z (t/l/w)) (t/l%w))

def Ready (j w l c : Nat) (z : Nat → Nat) : Prop :=
  ∀ r < c, checked w (j + l*w*r) l (z r)

def Matches (w c : Nat) (z : Nat → Nat) : Prop :=
  ∀ r : Fin (c-1), seed (z r.val) w = seed (z (r.val+1)) 0

instance (w c : Nat) (z : Nat → Nat) : Decidable (Matches w c z) := by
  unfold Matches
  infer_instance

section
variable {j w l c : Nat} {z : Nat → Nat}
    (hw : 0 < w) (hj : 1 ≤ j) (ht : j+l*w*c ≤ 134217728)
    (hc : Ready j w l c z) (hs : Matches w c z) (h : b j = seed (z 0) 0)

include hw hj ht hc hs h

lemma at_block (r : Nat) (hr : r < c) (i : Nat) (hi : i ≤ w) :
    b (j+l*w*r + l*i) = seed (z r) i := by
  have bound (u : Nat) (hu : u < c) : j+l*w*u+l*w ≤ 134217728 := by
    have := Nat.mul_le_mul_left (l*w) hu
    rw [Nat.mul_succ] at this
    omega
  apply checked_row hw (by omega) (bound r hr) (hc r hr) _ i hi
  induction r with
  | zero => simpa
  | succ r ih =>
    have t := checked_row hw (by omega) (bound r (by omega)) (hc r (by omega))
      (ih (by omega)) w le_rfl
    rw [Nat.mul_succ, ← Nat.add_assoc, t]
    exact hs ⟨r, by omega⟩

lemma sample_eq (hl : 0 < l) (t : Nat) (tt : t < l*w*c) :
    b (j+t) = sample j w l z t := by
  have hr : t / l / w < c := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.div_lt_iff_lt_mul hl]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using tt
  have e := at_block hw hj ht hc hs h _ hr _ (Nat.mod_lt (t/l) hw).le
  rw [Nat.mul_assoc l w, Nat.add_assoc, ← Nat.mul_add,
    Nat.add_comm (w*(t/l/w)), Nat.mod_add_div] at e
  have bt : j+l*(t/l)+t%l ≤ 134217728 := by
    have := Nat.mod_add_div t l
    omega
  unfold sample
  rw [← b_trail (by omega) bt e]
  have := Nat.mod_add_div t l
  congr 1
  omega

end

/-- A witness for an odd-index term gives the requested power-of-two equation. -/
theorem before_hit {m j : Nat} (lo : 1 ≤ j) (hi : j ≤ 134217728)
    (eq : b (j+1) = m) : ∃ k : Nat, 1 ≤ k ∧ a (2*j-1)+4*j+1 = 2^k*m := by
  have hg := b_good lo hi
  obtain ⟨_,d,hd,he⟩ := hop_spec hi hg
  rw [b_hop lo hi rfl hg] at eq
  refine ⟨d,hd,?_⟩
  rw [← eq, ← he, b, Nat.add_assoc]

end PackOrbit


namespace PackOrbit


def blocks : Nat → Nat
  | 0 => 0x13345b003daf0200368b2c003c534d00125d9f0010bd82003330a6003a3c7c00001d8c00237637000ddfca00292ee40000d66c00140f030030aead0039e4a60036ecec002a4887003b6743002280b3003eb905000785d00001c4f30027562c0025c521003b0313001bf1ca001bca4e00166221002e81be000ed9a3001611760001302e000a449a00277ac4003aad2e002d13fa0026f41d001d3cc4002746a10030bcb6002a387b003ae3df001fa0550033d8300012aa110039bdad0017166c0026d4e60032aedf0024a82c0028a829001f78930021877a00166fe9002f73cf003238600003e9b100222ffb001577390018db4e00366cac00301cad003777ae00037c830005bb18001714e8000261c800042abf000eedca0032133f000e177d00013d350007d41600124c53000b3505000adc34000da48e000fb0a90014d3b3002aff3f002a6a7e002da9050008778a00293857000815c300373533000a6c1c001ced930025dd940003407f002e37100003016700377f220002586f0026f0410023e0960016776f0030c9b5000a226c00137afb000a99970029a8f8003614b0001a85c2003411a3002463d800343e23000bfcfb0029ebc5001bd00b0013c7c3002592e3001cfca3001b262f000e7ef7000fb5730013329700053b9700311a330018f8d5002055140020d731002e6f0f002dd3300034e41600269fba00030ca0002cd391002dcb830035f4840004cd36001382cb0004fd19001e58a000204e700016d288001fa67e001b1c6d0019e424001fdf37001bde1a001aa80900231f2b0036c22f00288e4a002613c900290cb9002751b5001d616d000367550020020900338ba6002b997d00097b3b002478010013cf0800028c400021ba76002af03c00190422001e7198001c998e0029d19c00236a59002ac2c9002c87c100065ff300119ab9001c781c0020163600324431002249d3000864440030c8e800286a6e001c674d00189ab700323128002df6870027d346002a2124001ecb25000be604003297440029aa3b0001e18e00150c63002e093e000f6960001f73c700125bd000236fd20030c29d000d1db3002646080001491b001a7b4e000e999f001b09a9001a7572000db76c001e1836001104b0000b1d7b0030d35d002639660017913800109097000f3e420027f3b0001b68b10008b898000671a30002aa430005cad2000e81ec0005152b001784af0031dffa000f441c0014b987000f01800008fb3b0022951900161f27002c6333001b3ca10011bc550017d67a001cd7d900013d9a0015826800295264001c00a0002d9503001ca27300103fac000e43c2000623fb00248a3c002fe4c8002fa6110002210b000b3174001a9b99002aaae00026c5ed0000193000260cfd001c4ff7002fb5160000c1ee000d1dae0010a77100003a4000009b5c001d03560021b19f0015b4ad000f66a5001b6a07000eff020002b18d0004b7bc0000844e0010a40b00226b710007f7580009a371001ddb9800154d550008f38a0017092d000568fe001e8b8900261fe6000a325200036ff600034ba70000697800049a72000a99770014d300001c690f00264074001ee522001dce6d000f02450018f1e8001b86c90028b11a00173bb9001b0da1000d315d002b593e0024537e00160691001e4a7b0000bcba00021c3e0020b43d001df39200189ce0002b6f4e0018300c001e9e0c000b3726000732290008659a000be87f0017b72a0016efce000e1901000ffc79000530c50011826b0027e4f0000d59a50013f9fa0003d9db00195b4e000a97f9000c8868002383f3001c04e70007cd5f00254978002136d8001020890005d48f0006d541000affa40020eb080007d1890017e2b4002199fe001b6b940005d3b1000a027900061add000479ed00227c2300150ff900192e2c001f39450025e0b1001186820011d8a10011516e00214c51001ea04c0005699a00276b5e00292341001faf5d0027288b000fdce90015ee660020744600100103000a123e000c9ead000b52a5001550fb0011e384001db25e00162f69000e5da9001aa32300016957000bb225000b8e0a001d88bc001cc5660002d7d900212e7e000d2ae50012bc9d00236302000244290004df280002bee4001b49a8000937ba00162cc300017f080017968100153e1f0010bd34000d2997000769de0014c9f00005fdeb00083a1c0007f4ca00250e91000919c000038d89001f0ffb0020b483001d5844000c2c4b0025d1d1001a1b32001d87000000f86400175c49001b345d00017142001a507f000cd6680003ee64001a81e300166895000c0cff001286840010e7a80004760f0004a534000ff76c001a859b00255be2001e6941000b492a0020fdbb0002c6730024ce0e0002a7830012cf1e001f39d8002402f8000c7ff1000129f200210388001066df00067e7d0015a79b001515b8001a886e0023aa0700071bda000cd58b000710ea0020fa6400169cb6001977980012db410023ad080022c336001ac349001779f30021acfa0021e8a7002206d10006c64b0007fdfd001eb3170017eb6d001c1788000ab779001c2b70000efb6e000fea870013c22c000533180002f86a000cf8f5001e8ab40012d6a9000d921d000afcbc001e4759000fffae0007d8db000433d000223bdd0007f83d002043f50004fe57001b8306001bcad3001f654c0010b7280007156f000a110c0006a7e7001002fc00005dec00173084000a28ff0007b9570007d820000dedd1001567bf0020e40f0014906700196ef7001db2ed001131ed000aaaad000715dd000fc9fd001c589f001eb2d900086d4500194a7c001fc555001abb08000ca8ef0001e5d000062742001c4b1a0016ffd000046061000ced5a0003a66100118d71000cc090001664380019ce7200035f2000089e2b001f06bc00020b9a00042cb60001aac400010b90000a6c430002af0d001a3800000ced360014f0060005d8fc001b4660001c951500167c53000f8bdc0000327100135d67001b6bd4000d5e0b000187fb0008c0f5000fcf8e000d8553000af8780005f5be000d68260006d25f0012ef6800039fe8000f99110005cbe10003ef870018b97e00162f3a0008109b0006e67b0002df11000154f90006e46800172176000057a100123414001306e700057b4e00046141001c5fe00016adac00116460000354290000f7b9000da2c50009850c0004aa4c001a3de80018668000175e550007ef6b0015dc610001ce8600197db0000137e300125efc0007880e0013564d000a7d2d0006e55c00062c2f00016ea9000f21770014c02b001aeb430000684d0015a0cb000e63650019fecb0007e8ce0006b3b40005504d000d62d8000d39a300055cde001373db00027f8900075b69000b1f940003e7de00079502000dc1f500064a7600054df4000df7e1001820b7001826dd000b205a0018844800137cba0016155f000a4abd0018e8590000f9d2000e536d0009c3570018b6e700112f11001627bf0012e8a900093bf3000a50ab0005c480001607360003c8540009658d00012ca8001101cb000f15e900095c96000ec484000a455d0016960d000d0d0f000c5b060000902c00105db7000e96aa0008da6d000696220010ae40000dee03000e2eee0002cd5500009ab000060b1d0011258c000b3c3b000bd1740000defa000b3df70000645e001626c60006987b00089e6c000554280000dae6001095560006153e000ced26000442a800155815000c0f3f000ed649000093ac000a99120008afcf000131960000df51001440590007101d0014b0b700141c1a0005dac5000867990010df53000d48380011846700034c440002ff02000716c600053c9500003fa4000f3059000584d200088c200001298e0000b3e7000ed95900040c570000bd620000f6d2000d19cf0006292300127ff6000ed75500120c4600048846000db6a9000ce95d000b07990004b3730005353c0006184e000aba54000c344c000faaaa0001738a000fd573000a6b4200053b65000a6cdc00077e320003e058001286d800017be50010133600055fd7000a2e96000dd9ca000b3e060004363600038b010003df5400033623000de825000ef8ee0007b70e0006d93a000f7ca7000299f4000e31590006ba070008f0e60000b613000cb9120000197d000efc150003344e001076b8000ff48e0003decb0006e0aa000834f900003c24000b6485001000900008275c000f6ac50000524e0000d6450009146100076ea90004f9e600057bf90000e0e10008e2c9000ed25b0007be5d000fb1b4000be3a80002e44200053e6200040873000395d5000d930800017efd0002a57a000cb9c70003d9d8000135150007ec390009ead8000bb3240009b8f900025972000680980009eea200000b900006310600009ee900023e3e0009544d00025c100008a1690005d26600021cab000b88a1000b8b760004f11d0008d5fb00005b070001d9510003fd780009d719000bf85900041b5800046a4b000aea540002651a00033997000b21b100025a0a000a08780007b79300034377000b3b720006068b0005f9e700096f31000595ee000284a8000bca1e000a891e0002c175000b110c0003bdd80000cce3000b66af0008eaf90001925a000211570001515d00039f460006f8d00004938e0007f7440005456c000793200003a9990004f8230003269900013f5f000a6cb10007acd9000954770005273e0001e540000015280008cc7e00068b330002c2f6000a25db0006c27a0006a87b0007004e00050eeb0002d02800001703000901d00005676900018671000993f20005c34a0001c30f000813090007ad1d0005f8560000d14b0004bddf0000e9e5000599f80009871c000416a900079f2500044d000003b7f10001526700078c5c0002f6dc0005e64b00029c1f0008dd570005f0820000cd1200042a7d0004694f0001d71f0006b63f0004ed590002e13b0002301f0003e4020001ee4a0000f22b0000c0ab00012f7400041d80000318320003d7f4000063df00022e1b0004f83e000371860005d336000616b00004722900020f9000043fc400034d85000591970003e32f0005238f0003fe7d000024040001a97000017f5e00066baf00013f21000527d00002a036000483010003cf91000059340001bc6c000118f800023ee80005a881000334b7000170dd0000ca44000372340001de180000f5f3000049360003bdb900050b380002a69100052fe40000e58400002ecc00031b7300046d52000440f800036a050000a0430000e383000197d3000470e400022874000217a1000296d200042d4e0003acf70000d7b700032d8f0003982e000406a8000424560003aba40000588100003120000306cd00039fd80002e899000327120001c73f00030506000225c5000202cf00032e1f000341d400028baa0000f8970001183000012c9e00021057000135a80002a988000222170000efee000141e10002a307000151c100021fce0001f24b000189490000f1700000798c00005d450000fc6e0000db590001dd350001d24c000166090000f3e80001830e000110d70000b90600009d5100018486000001b0000153490000a6bf0000a3ed0000b74b0000a6050000e1f70000dfaf0000966300005a3f00002cff000068b1000029ef000080260000580c000003590000388100001a9100002f03000029110000139c00002fc100001b5f00000a9600000000
  | 1 => 0x4d9c290014396e002eb390004e038e0044f56e004f7688000e333a005659d40042f53200765f2b00442137006f03c2005fa726003621d1002bde3a005be3f1003170900077b8700013db9c0006ea68000c640c000f234a0023707000513c64006caea80036031800668be3000c28c7003edc430025003a000d24150051050b0034dde7005c5efc0075b2c20039fd560060c56f0020a2520048601800712a40006d3f680004d7e2001c12ac0077e8d90021b069001254c90008bfb9000a5e530042e6a3001a9a6d0038fc65007970a2000929670034c7440011a3580063845e0019860100749be700039fca0033f277004032970078374000543665003ed2bf003379c80059527e001381b400507a5b00070e13003c7955003b5a740007aba1000d527800181b8200591772000104c1004cc7bc004ff63a0012917900373522000732b800788bee0032fbd900425f6f000397810043da2e0028ed1f004b78c30053213a00165c760033c5dd004c723b006bf00f003642b60079aaa40003aad50047d8950052c65000407ac6000a826700599bc8002367e5004289790007e8880051f08e00786499006f84fa006a11b500080447006631ca005874fb00172e980053c621000f7eeb003e0d99002017aa0049abbd006b6d0f000d25530068658d0017cea400196e850024190a006e0d710036c1b60012c6a2001a089c004660d1004ace97004f86d5007151f9002f38440014df6a00538baf006890c2001ab1610024d747004ea44f002dd5730013ef6b006127eb001403fb004d2c8a0003031a005c313300287ac1001626870045aed4001b00f400074fe100121e17005befbc0008203a0075481b003a4ef800213698002ec0de00228292004df0450060e740000cba9e0045ecad0052aa28006530fe0009f35300001cd00028f588006cd5310071dba6000cdf8d0024d08e003b408b0061e2c1002a7ca2001c38f6005f33290051182a005ff038001381cf001a6d63004466f9006550bc0043ffc80057ef0100507ef800501d8f0014f032002d121500637234000f934a003f11e50048dd560063dec500412456003215ba001151b9003d3997000fbe3c00118f320026e198000aafb10048461a003383110043eb17005e6e28006dcd49004692170051787b0028db98004ba6aa001f1c4d006e6648002a85d30042edfb002d53f0005d1de2006a480200465ad50056f3b50036d4ea006586df000a84eb000cadda002adfdc00059984006678e2006adb130046517f003a8abb002cebef0012b82d00264c1700413ea8005d71810033164e0042a5ae004ba05e005b52390009dca500067327001fe859005f35a10019dd83001c2fa7006a5ad800033287000ea8e50060e1b3003bce5b000854d600664c9c003ad5ab0031ff840026db0800154e25006f71e3005feb4f0036fc14002449260050c5ca006d2d44000e582b002600cc001d85d00039491e005cb9fd003519fc000d5af9004d1b43002eb9bd003a7ef5005e27cd0026895c004b67150015f84d004179070029c09e004b37d50019f69c0037a574004d978a0052f2cd002ad0bc00205fd70033d2020034000900160c9e000edd56001dc58b0029b76b002dff52003bb12f001ae929000ffb630010fa4c001b100c002473df001d2792000787ce000c868d004d43590029e4e10016989d002fef9c0045c328001762c6000b6ed600000d110057ad9e0019e85c000283f3004f573400256f93006675de0031eb2c0008ee7c000127d50004d8de0037465f006a469c0024fb990057c4c500328e8e0049a73b002c965d00370fa0004762a40004aaf90051724e003bd681000acdd70034605a0042a6b6000f75f4003d816f000c2ade0040496f005048a20046f8e7001415450021c1d700497eea0068ae3d00071d4600443524005c027b005299a100507a2e003208bb000a78f10043df52005791a8001cf6670053613d001b5af5003bc66f003c65ef0064b5e5001f6a03005044ad00581f1b006818b40035f134000e10f60064fd0300263b5a0007a618004ce4710032475d003786740031ab1d000649e5001750550033e98b00519fad00158c96002fb3d1004518770034491f0014811b000a735600618fce0024688b001b3a6d006255d300417e050005eb860001c6a30006160f00246390003106ec004a15030034f777006206e70017a44b00304b2f0016bd110019f2b6001998eb0048b327002b40b1005b08990028b348000a0ecf001d47a5000a7feb0058a9860027ad9f0019853c005d2d32002800e2001a4e55000ebaaf003a069b00069bfd0050998b0037e6550005b0120002531e001b71e6000441f40056805c003777ae003953d7004918260048e8520030d9100053eb78005a7d5e005823320016a71c001a41c2000ee83d004ca35b00570f7f005c6303003faf0700340e450047ea55005676b8003f0c3c002571b900368161004e9b390052c8ed003358fd00226b9b0042f4f0002e658c004af59a000ab7880005094000469fcf003c98230036ef650027d87a00202fed0042508400243bbb005b3c2f0010e17d005e97a000105cbc003eeafc00264ef40058c9fc001d1dac003b843e000a6d5e0060a689000736af000fc44d00078cf20021e74f003fe8d100212ca700113238000733c80007c149003d3af4002b58cd0038cbb4004e90b10031720a001497d40003ab8600156792001dfcac003ea0f800588df8003ceac20009409600325c8d0056aa6a0017589e003ff2860033a88c0048b2ab003ee17f00093b5000219075004714bc002a0b810014f347005a893600297d1a004526e00037a05700539f0c00153eea001cbe2b0023a33b001c3f03003fc783001c2e1d003fe894003ab546005a7c070046309600307fa10045ec7100300d8e0030a06e000b314a0032f92b00184d3f005ba60e0045ba700044a829004a58b60017662f0008f05c0040ddf2004b72e50010065800497281000fff6d0006a1a5001c24ec005a6e4c0050929d0045a825001b5d5f0051594c004f46250023be3a004f492600477e6100386070002bdab4003704b9000fb31d005ab97e001c56d7003f60a900115996002adda2000f6b8500044546000ca59600290df4004d0cc20046e35c000c17bc002f7a050046c901002d53ab0018526f003852b70017e7960039f5ef004ae04d0017be7b0045e8c700332ae4003342f600388fc700356368002f1153003ff9d40046c7730022b71b0032259d0022c3710031c6a2000124b5002e9007003f089500332a340053c424000ab81c00073c130024b8940013988a0058ae8400026afb000f3e710038495e004c85ac00499dea003b7d79004c307700374985000a70d60040a235004b14b100144b18002c39ad00519d5d0016da8200041227002002ff0013865e0016d9a2000a331900369b6400092d7f0042f7990035a954000c290b0009b53a0051722800567388001ae0e0004a045600070e6a002ce34800226df5000e7e370035a0f90040aad600198d350038624a000e656a0011a91c00109e12005531e1001efc65002b9f010040f93d000fe9be002370000000c0480011ddb20037476700507c0500520df000240cd100039d590037d2fa00238a2d001ec037000d55ac0047b39900515f1a0017987e002dde32004649b5003f208a001aca9e001bc03d004235dc000d44c1004fc130004cd51a00010d89001ab901003079e50026b3c5002115b6001001f1002d841000158403005006ae003693300014b6090036181a00124aee00417b000002cf37001aa148001da954003b6034000a7ac70020e4e1000dfb460051a30100368657004ec6d9002ddb4a0003986d00407a930050f1df000cf87700544c4f001fa810001c2dd4000efacd000c26d400050bac002e93d6001bc3c30003e904003ac393004d46d400401dd3000ab8ba004ab0ec0043f0580053683c003b9c880043c2970006d66f003fa4b40042ee5a0040e5d8005090ee00223648002131010014e3e70051d60200107c5c0010856300181dba001a927a00060074002c239f003bd7290022e6440044fe80000dc3e2000b82a80004bab80010fd5e0034ea5b000c2850001f22d10026b1bb0000244f000fbcb50034fdac0038543e005072fe002ab78d004c804e000b52330010492400378b8f0040afc1003601f5004026030044593f0018299f001b4b7a000b5cc90038bc330010f071004b58e100490afa0040972f002c1000003e8cb6002305190019a175003df2d8003696e40039f498002a21600024bc4200198563004e2874004a58bf003c5d640030f6a4004df6c10004071b0046d539003c97eb00052ef30031eadf00177ec0000ced89002b6ab0003e39cc003e401b0042547b003d477c003d69060002a694004b2e7d00223c4e0031c7d0001dc54d0000d13a00415bb90049cf20000f8b380038ad690008246d00473dfb003071fd003fda140009e65c001e6d4800154b260006aa0a0007da9a0033cc4700243b81003b4254001a1be4000a9997000a2e0c00168c9500408525000615af0029efb4002eae510026a92300029f960010458d0001b93f001a941700326a1c00082ca5001d46630031b0390033b91900180f23002b74db0015a0200040165300167ca00037204d0016bd1e001d23a600479a7a0043193e00231df20008c7bd001c2ad70001d50800459fd8003b871f00427695002a8f25002203d90019940b0038be0a001a6132000f260700149318001f305900144cca000fe2a9003ca824001c146e001d0f31004a4dcd0002a04d002979f50036272400265ea10009f7fb001fb9230019cdc60030d52a000502300027788f002d7896003f4a3700106d0800396e9d000bb8ae0003a572001202b0003b4c0a000e8ccf001a5d4a0023402f000b52ab002c1333003b71610041d2d9002b54de001d0c9b0007810e000bb5a60023545f002952f7001cb3e8002f5383002d9f1e000aebc5002289c700266d9f002784b7000d494000092eb2003c59910001b04300355e72002e960a0009c0440027e2a8000f0a5d000d3f22002d4f360028b483003f2b290008efad001da4e500394ec800256c84001d5a6f00209e23002ec86b0021a12e00150ccb00257ed6002edc70001ae182002a8eee00256a56003fbab10017b97f001b5fba001b3cb8001e067e002db23d0015ced200102fb6001bd4010036e4c3002646d2002adbaa002cebfa00307e4f001d76d0001a2f9e001bfcc0000eac42004299060042068b00340ef20029a6a20013e0a100241eb4000101e4000f0cb900058b920030f002001c361a001265220037f31e002ff915001907c1002afe2e00356e6900006842003550290038dfa1001081740032778f001c8ea0000c713e003fcfbe0026ed61003f62bd0040234b0011ed25002fadeb0007db150029ab0f00198bb1003269820030714f003a834d001bfcb8003582c7002b1167002633cd00266c81002b7ee6002fcbc9002ce3330027a5bd0017cea9001dfdb7001d6e8100405c7100228d6900164a8a0003ad6f003715be001e8d8b000d774b003a121f0011d4780034f74f00392395003a7b9100157e05002ff3650038952d0013038200060007002f75f90039c9fa0020738f000529da00211d53001a6844000ac1c3003d66dd00389d6f0008c6380034c046002bc804002c8c4c0022d00d00008662001ac417003da97c0013345b
  | 2 => 0x564b4e00244db30054fcad0019dd93004275d10015dff40057652600a2c6f3008ff99700473797008f8a59000763f3000e9db100b250c100838960004f5407006b07fb002093c600b0979100b4fc9700b10b6c00adb3b6004fe58c00773506009da528000f7c3e00ab0ba2009941bb000b1f160010002c0038985f00913d9700a28e70004a7dbc004c7ff80066148e005b65e900729f09004eeadf0034ff860048a6cc00183bec003fea57008d9e5b0058e23c008d9d1b00a6fcc7000a4eab00acd550005715c6006503ce0004f0b100687d240041b4ac009d4f78008ab457004d6cfd00547bf500012d1c0091b2840055ee510052b96500678eab00122ccb001439050062c3570044e6ef005791970013ee3b0099aaaa006cec9d000f4dbc002fe0d700a4afdc007f4052005d487700480694004d50c200ad146c003059ce000dcd520054b4f700b6389f00429b1200acff27007fdab900432c38002be93d009bc7020097ce3b0027462600b4e9370021a90c000053fd0096032900b3f59000224cf00054d6b6007a22220049420100692535005464ea0009042500876c630044642100883af90085e6de009a519800ab5d88008dfe1c0084454500a09fb6003886590007c94400495c5a0088109c002b180000437b4600686f66004371bf000103eb00674779006dd467002a228b008bda6a0007effb006411170090e34000b4a52f0042a9e8006b3434001835d600a3c28200261fbf0041246000640fd5003365410060132800a508460000641d008ff6ea003623e2000d8b1f0095b07e000d38f60056d05600235bce00697142001c8c1d006884220077839800842dd5003e8a27007b57170072b88600380c9a00af409d00696a4d0061cd1e009b4b43008392ee0083dd05003abe9400afae7700526bf1009eeca3004ec395003b6d66006f56c700a5017d004a66ed000b63b00050a7d600517e3c00757de9009fb035009470980083eb9c00277769000290220030e768005413a700660bb2004b9fb8001bdd34005e5990001bddab006503bd0011477800993874003ca26c0076dd790088fd3600a55ac5003c1da80004df8d009d29cf005de98e0063cc0b0078eb390026957e00ab32cb0080ddd900374ae60084da0e002a8dce00138b0b00b178f6005351fd00a2d3b2008f68bc003a52ba009c9dd7005a532f0054e0650041247a002dd8a300579f060016ffb400a087d50068db0500a2cbf8008c3dd6007c886300341ed70060a23e0081d1af0029e8d4004842c3004795c3004731e8006b7daa00b067b3007a1de2004cada700050e3600319a3300347f9800002b560011141300845ec4002b7d3000212b71006e10ac00a0cbcf0049d4a1007f22b600309bf40080a5d20029090b002c493c00965dc60061b71800a6fc8e00a5028e00071535005494f4004e17fe0050ca220078121c0003e36e001481c300957e580097e0280045771600a216dc009d4df5006943260034dda1001025ac00699345003c150200abbad7002f424b001135ed001e2e620072ecdb00865a9a002088ae00802c9900584293001410220053795c009e3d8e0088437f0054fdab00ace980002a3a3a00868a120024bf4600422de2009e15990081bbb100a39e720029133500388e5a00299f4600399dbe00938e5a00422c380007b643007f6761008915c70097d1be006a38820049c88b002effe100aa0d3b00692cbe0034e9c5000a86a6001b1b28009ad0fa00a73eb7009874980095538e0063b7700020f78e0027da2f002a0f54005779450080a810005b21a30084c2c70030eac5003e27280004c9060069dea1008c101a0053029b007a911b000e830a0071e0d70092f904004269ab004347190041cfc2002fb8a9006d8d1f0045083d008bf739000b62550038d3c800a83b37001c0b70001bb9df00a39b6c005aac1b0004f9b400369c8900a4fd1600591fbc00090f9a00024b95005d65f0002c9e66004fb0000031e13b005fbbcc00814eb0004e6d8a009aa804000c6b7c005febcd0010fc2f0076b02a007259ca008dfd87002e4b35000de70d000995b900a327aa00478a4f00480203004a45490082397000028f45000f060900143f58007b79a000a71cfa002e7d60007f2709004669ec00218131005527290035c5eb0063c867002234f8007c70ee00676f130043f1990093c8050033659d003d04e60085256800994014001f4cc50085fdec0005c4570017b61000223fda009731750049254e0093d88f00792608008b17f60017bb280027f2ed0020387300a1e63e00553358007ce68000722b4d004d1fb70082a25400764085000abd83003f5ec70009071b005c9fc3005b210b00241d770015dff300216132004d15910040f4ac000075cd00224dec001ed1e3003f6ad6005b699700440bde00635039009e1622007881d0002ed2a5005522140048d97c00421edb005c3c15009b52820051795000690089002f0b5e000c8ad00006cef40004c52700562422006c1a5c00101147004f55f70062e4ed009bc2840089ae06009828d5001b505e004245af000202cc009d84740045440c005613960080275a006c6837007754e400824b7e001b6456002e6eeb001156c20068b313000a7069004425990049d517000b404c001d6acf00286fbc004181a600759dc5002c9a750056de6f008b8b9a00364b800058547c0059dfae009a98e2002a07080057681a000ca6a4001260cf0005cf0b002100d8004475de009641fc006461a9005a66110072152b0076249f0058bdb40001767a0074bd1c004e86720048236d009e6fd200702449003d399900896118004c4563004a4bc7008b215a003321f50028fd120024c9ce006fe92b004ec58c00565926000f5e8c0090e1c000509e780096eb0d0065fa100045b0040064e03a002b71ad0032c1cc0018fbbb0014f122005832f40032abdc00205123006c12950030eb70006608a4002d97610091ff4300982902009b6f86009943c0008fb2c800012d84000a07ac006a5be3003b7381007d4300009694e8002bbfbb009cedb6006e155b000f63ad00053f7e009d3e41004679c5008c9ed9009178680039185900269919003e83340058c6700007c94600287b410063c1fb0025ee300061511300687ee3009cab560071f1e3003077fb001ab3c50098c845004ee089003b33190089c9a50059a3c300139cba001b450e0066028e0017c0440011dc06005577bf009444ff004e032a000324d60036cc1e008ce204006a00ed0052500d002c70d000159cfc00841e170086dab7008c2dce0013b6a50069630c003aa754006104a90050cbe900829e6f007b09b4005bf858001cd5d600574c7d0065f906006bcb3d0097e174002a978f003317d600027b3e0028841c008e326f00229cd30013b4db003c15540026bdf2007fb2c7008d203f000f62eb0088400e00114c2900366abc0098f3500069ee06006666f80005302f007280b30048ec9d0077a62600347bef000d72c50084d46d001ed3a8007b3c2b0040f1d8002c8b380050335a0070b82f006b6f52007f89d50073ede4005c7148002ac84f000a8cc7001bc11a005ea726004c8f59003fbdfd00245817001fcb4a00404819003d44d30005536a007a2c2a000ab03c002cf00f003b5472002ac23f0036c3e60064e45b0033298c00001093008ed9bd002d4f26001de7150028bbe200108def00185d1f00039bd5004e78330054b60e008ce40d003eced0004ae58200939b890036d3f50045d527006922a700777ec60002f97200705641003d769c001180c50057c73a00047359003dc1b700253bf500193bfc00015f57000a00430089b0e300766e8a001bc012001fe9120032b529000ea2630029074d0083e779007b263d0055576500600855002285790070ab870088a2ba001fff83000a0915008b3975002f8146008b17a7008edd7400272d7e0046b559004ed6f5002d3974000e049300536fa40065340e005515c70044f8ac001eab40003b2e4c0047ac620057cdaf004c6da9008cc5fb004e74f9005f3e8300204a2b00580d940065756c00801f880076653a001bc06d007b5f040048abe2003689f2008734180025f351008a24f4007609220060151f0010775d0017dbff00233c43008f81840063698c00129cba00046d6a008d87ee0062559a0061a6150037174700165e62000f8a57005d4d0b007b22950007d03a0034e39f005ef07200818a8a003acbd3004492af000b28840083fe020000f43c0058581b005506bf0041a9af005d6e340010fd8d0083dc3e0052b0a8007e2d09003cebf100581d990066760d008c64db00382344005efdfc0052001c000cadc80028a533005c26a4005603760040f2b0008655d2001da28e006d7597001c13960051223b005c677c0068cf8e00104d31006686d80042dd50007e941d0010cf1700361d090045082c001fd6ce0077b9b300812b3100233f22007965ac0074c7f2005cef05007eb7c2002973ff000a41680027200800605fea00845cb7005ab6ab004f0238006d006f00561015005c42e50087fdcd0003b2c1005750cd005d8e170030434d0035d45a002e8e480040c6b9005d9d720016d74e00644c8d001924bb00819f5d004215f50087e16a002dc4040010ac0d003e20e30056e02600046e820011c75d005713b80083b9750011575b0012505f00412e7f0069b4d8003d2b340011a3a6001638d40047aa6d006d3fd80017eaee006707c00036b6b7008666cd008538b5006c9866004f09520019daa200701db200773079008270fd002ab8ff0013bfb5000ebc90001a19610031022f001344ee007b45e200392dbe00253a44006dc1a80008bf06007f799c002a76830087969400760a4e002b82f30069f671003e8e26001bbbde0011123e006e08150083efb80028d21a007df374005baae0000a197e0081d136005b2e250060ae28007a98150055000c00816ac7002cc547006ece7e003acf4a003d87630008db510027fdf400054f39007d891e007e5bc3000a0938007c466f003907bc004f7320001fa70f000d23c400072c74003c69e6002efb1e000dc3880029573a002110a50045d4c6008710d20005ed5b0008beb20060246d00215c5c00277bfd000bf9890001d0fa0004e70400027f23001c9d51002ab860000fdb47002eac57007f02950063daa70060ac2e004dc714006f02a2005fbbc2004acdb10068246f005e1dda00026f52002a3c0900260929004504b2003a1ede0013ca630080efa6002b6a32007b3e58002a0fb6002ec9aa0075086d003f54f300095167006285280079297d000243630044a7b100431fc20044b32c007e47eb004f8a71004cba58004aef3b005d33c4007b893b001359d10069ace50035c4890067b94000050ed1005cf5ae0067984c00647d5d000f8206001ed758002f687a0074bea1004908d60077b92b007a132a0065b30a002cb95c001d8c1f007014ef002120940063b2bc005b74cf003008e0003f811e001a8ed300037ff2005bdbf5006f0760003c29df00327f11002005460059e7f60048f35e00248e380075b92a0079733b0059ff5d0067b1fb00389bd200042ab70009079a003f23d50006948700278fbe000c7e75000db9ee000b8d2a004c3a910038d8eb0055209c000d1be700382b50006f1908004f6776007b2bb400618f00002d0a7c00121d73005f75d90030bc32002d9b18005ceedb00552a02006d927500008032004d9c29
  | 3 => 0xc3893200171c5f00f72c7900d4ec4a001ca4aa008b09b20096a1ed008fec97008d980200d2cec800f75ade006760e700eb1c1a0033259f00b0707900d6caf5008ed49100a6994c007e970600f7d281002be65b00ce30d500550664006c21670052d5d300287ea1008132a80045cf4500a6052d00b4fbe900ca194a0088a47500a4d87200ae50fd00b3412800a9275600f4ea900019dfe300cccc5200971c8000d5bb89003fff3e00c24f76004d38100087c0d800925c3c000118cd0075f26d0055edc700ea6575003c43f600a04360009de6870083e26100bd0af30061c5c8000af5a40032046400c7a579005e97af00cc99040036717400c78b5b00a80fcd00e5cc4f00b247c100c337980001cf0a003a0a17006f48630021b66f007cd07500479ec500107c6f0026e79b00dab37e0025d5a2005b28ce00ab7fd7007c3b0500aa0de000b8a9c100cccc9800324c4e00bbcf4100716d5b0094d8b50023767000ca189a0053755e00db122900860ca9001e0dc5004a1a4900d50e2f00f4ed0d007a5f500095a2d40029d70b00c9ae8900aaf699008020e500e522d900a273cb00dea5a000180c6f004fe73400a93e61009209fd001ea30d00382d5500ab2f9d00853f520005081e00e4d8dc007a7bbc004ba85000d239d800a7609300ed307c000ad293000f5c0100d776a700a32bde003d545c00f168a500c9e1a500f74a720040c5020090905c00431b700077b4fd00b256e700cd9eb7006420d900b8fe8900f65cf900ebd16c00ad2b2e00b784d200dcfe76007a5a6f0057ed5500c8126700f04de4008c7f6d005705cf00b5423000d95e220060b7630086bf7a00b48b3e00e94cc300e17bd1002d517300b90d2600c989f5000f96a2002e92ef0047bf49006d4a3d007fa950006745dc00c6dbf400b06d78004b68b500ce7b0d00077e0000507b7a00a1b73900c32a0900a4b06a00057cbb0062f78b00d2299d00960aef00e0af6d00dd2e14006cef8700d4083b00c691ab00d0a36b00d85fe00086a8990028496f0032cb9400639e350086e4c00059893500db5597001dce0f0051b50200c9931d009bdd550073d3fb00466a02006010d100c82edf00354bf000653f72003745c60015145e008607db0088c3dc00b7c74a002834640021d810004029cf001cfbaf003cb106008da4e9004d7ea10025ba2f00d352d70006573700dcadba005f0428006ded2000a3aa8f002821560035fd1a00e4da560061b7f8009b71fe0074829c00a9c34a0026fd52008e37d300a89a3a00664d9000c2b42500db69ca006f05f300ed3b0d0020326100ca7e5a00be94ed0098284a007460810059e55f00c0dbaf00b52aa90061aaa2004a850e00e124f6004975a00018820500bb21650088a7b10088d9fe0074258400a6e79d007fb2bd00d94b7000eb6c9200805edf00a103e200c7a4dd005c9bec00b35603005887e2008771e700cd9174001bd0aa000ee1570047117c00e8af4e00b3fa7d00c7aeef003af4ae005daa3400db502b00d8661a0056a0ad00dc7af40029604100d8ac8b0055f53d00e895b7005585bc0000f906005a3ca9006f22d200c1bb55002d337f0092290b004cbd3f0038add000d3386900c883df00888b31002ebd75005ef792004c471f002afb9a00a5fe08000bca94001a3ffb0016a1cb00df8a8d001bc708001ae1440070630d0044f03000e91857002e89390079fe7000c2c41000a685d5008c843f004cc90c009105fb00b0b55a00a77139004b8f8d003b6d19006b746100798fa6003e92d000a6f3880093f00d008015d200435c5000eb3c6a00dcac6000d3efdb0046742900331c8800a66c75000994d4007f486e0034e3c8005c41350008e0ae004da39100ab66670055499100302b50004fb37b003ea1a400d7c8920069602d0001b85900ce439a00ddfb6f0053c1f2008c55040086a164006dbac700512fd000e3047000522cb30025303500ace56f003343630079a8d1009fbd8300c9e94c0005eb3100a5eef50052e18f0006151a0079a92800864c63001fa0f0008c25a80027852f003fc42400e7d1c50045fcbf00395d1300b49a470090b508003db4a200a3e96f008a363b00b7fd1100d8c00a0053fe2d00b759c200a2422e008868d30059c863008f881c00075da100cdcc8a00c904d90026a1a90058dd8000122b8d00ce600100597ab70088823b005894d200d3d33300717c1300d9ec0c00e3eba1009de40f0062cf860052dd150086515c00699d63002ab883000bd70e004cedae00cb22eb00280dc9004ae054006c129f000448fe00407a2c00aa938b00dbaeda007a4c8d00a5659c006fc22600357c29007f917500d05ea7006a654000a83912005cb75c002ce4da00bd2b800094915b007dd52c00e1f9a600de19ea000e8a71004a98740032f61e00a5be80006677e000d46168005af2f2005fa9fa00ae4805005b891b008b74cb0089beb40075b1c300723b57001720b70091a6fb0024e6c10012b4630083e6ac0097279600ce408f00bce4d9002cebcf00dd4fc300d49883008a3dc500b6559e00b00aea0077f279003befa900ce0f310067fbe80042be1c006a6e21001dec920036f2da001d0596009419f1002e814600972d420089df2700160ca000c8432d0036e9d20047652e00328ca8000688aa00c3a0ae00cdecaf00df3a3c001553b7002764190002b2a5004ebc0b004bce5800a9487c00424f060045d05500b51689004e614f00986a49007df880006531f00048693b00a0db40007fda95009995f100adb4fb0079deb2009e6362005c16010060f79a00030ab000aed44b00a39ff900cf297200c898f30050c4cc00021f2f00a6e02c00d6db0000a21676001633ea00c65ffa00bd9574000442bc00b61ec600a7d43700555e9b00039e86003d7f38004a3d87000666fd007c4aba00ccab5a0056937b00ac28e20097c0e5006a141f0004ce750031eebf007222c2001a17260086c00c00d286fd004fa1fa0004f0360011351f001b38980015dc1e004bc0ba007f6afa008496af001d3b6200bc120b0057195f0063c6d8008f747b000888a000a98d37004046e30066ff64007fde4200b4bb9a00c251fc008f4f0500605c03000740490054404a000c0f1d00045792002f7b8200d9175400d2d72c009642b0000b8fa000c0579600d197af003e22b900bc992e009378aa0028d6fd00a592c400cc19dc004685f0002e43ea00445f5300d3b83300067e8c00d21c4700be6c510016f409002228c40000a5170016879e002c42b20003874f00512ca200304cac000c1325007b33df00173ac3006692730097c8ff00562867004d342600d0e084006c2e7e00a40a1c0038bcbd0095d4830052cb8a00d697a70076b780003fc024003954c20061bcb400d0d4c9008d0af70054951a006c125c00b75f3800b1a2a1007d762100454a600048847500c51cab00c787cb00ad7c3f00d4c717007083ee00891d9c0017a676004b700b000499540080d7db00c3083b00c38ea10089640d00a95b0d008a8600006b27e8001d4e79006ed33500655e49002686100010449d00686acd0079b55b00a1bfa50044054d003cfa5b0069c86e0069be4200160daa009829f600b8514f007ff6300027f6af00910c8c009c81b300452c08009ae633003dbce200122f4a006d2463009d88c30093b8930053162d00766e700030015c00c11f29008aeb65009f531f0044b1150047505400196fab0060b8a000c66e8c007f6637001a4a9d00389b76002dfacd00c9ce1f00546dea0052988a002658490037409d00a1a6830009760800ad3b9c008bd435001da3d9002ff95e00698ab50035ddfe0049593600a3012600a71ef800ab12640050f04e00c930e7002a982c0010903900380ba0008e4551006eaa3900cd367200778d0300321931001ba34300476e2700a69ce5003da7a400827d92000917d70093dec60009507600b075b2008f747d00a4921e004a3e6e005a4fc4004d7c480043fd6e0089db340050d7860060dc7200bd34f4004d15de000f732300b3b0960048c28d0041fe0f00a4ba69009eeaa2003f78a900114605009abfb300cdc59900aea4b600480a8000096da8008a586c0067906e0069f0e1007963a1002e94b600a5e6fe00a7b25f0081dcd3009b43e600151a8c00b1980a00a48ac100a1161200982e200058ba6000b1a51d003fa0b20073959a0001415d0033f5e500566d88003e9feb002446a300caae40001b3f4c0072c40b005257ef003fc5f800a1ea7200c04d2d00bb0237007450460088bd74005e5d41003c83b40081feb1005eeec40023081c000a907f000b66d200194ef800146c8d007895bb0013037d000ac7560083795f0058e7f2004de54d008b6181008b13d40040f10000a0fae20075508d00b413730082b52300a2957d0024b4c4007cba4300667a49008e2743002ed9f0006b880000ab857e003037df00baccd800745916005289c200bb1079006c2546009e5435008a921c00252d0f007896260052b57300c441d100492fd2002fde080084e28d003b51b5005f4472006e35b0003d060d00bf3b7b003baa0a000eea0d0002aae1007ca0ce002844fe002596bf008d5fe000cbaf3e00b1b8970029aa660012c388005cdf5e0027240100b89a060060808f002a4d8500a3f1330072fa050005bebd00aef3a6007934430064a49400818f9200a813f20041dd4200603de9006fbc77008afc80007fa3610029bfd40062c395003eada700b05c6b00043d62002770e10095759e00396b50002755e300069fd7005dd05f0023dfd20002f00a0059a7d300172d260024f543002f0a410017e6fb007ddbe500a1c1c200c92aaf004e76e70029986600c000c100a13cf7002eea1100029278000828420068777d0027a5b700c1216f0085b310008ae9ec00000cc300baff77000935a8000352400040490500036683000499000028672b001623310093ca0b003dc27600c349e4007effc40009bda6001f0d02003ee5980066ebe700892d700052c8a5001c7bea005eee1d0069df1c00620b130002e449007e2a3e003013e5003d399b00a145420058985a006de18f00b415b300727a11002a11cf0041d31500a4a397003bbdf900789962004b5ca00000e959003b59800098653f001b0e35008fb2880005986f00c59fb9002caf4600273ac100a972ac007b63b20080b7da000ab430005f12670069394f002ee66c00b3863c00c17dc800b0dd840005384100727e760076fc5f009156ba001e60260047d40200a8043e00a3c2440041cf31009aa7d2009959f600632c4100214ad90060c4ef009b9099008c103c008980c8002c7b330013cf90008c584c008aff2f00ab2575009f91cc00262a0f009bda6d0062ba3200737e6a003a155300161df9001f99b3004d24400058757000953d9a0023327c00bb40f000185c44001a7e65007b2487004dc6d10026cb19009974d40049b697004ccfed0084d5930085d3d1006f221e0082936500358e84001fe928007d9671001080fa0089023c00463040007e3bc9002db2a0000a7159005fc8190055fa7400a91182002a772b0040406c0066eb3e00664a83002324f70004d4210062d13d001f94b60069fb1e0006f2870092308d006c6a9000704d4d004b8a630007d7b0006c3ec9007aa7d60031366e003df8060071f8a70062b489008e690900041133007f98e800922455000064b50044acd9005a13d2006a4114003f44e200b1358e00564b4e
  | _ => 0

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4000000 in
lemma block_0 : checked 1024 1 2048 (blocks 0) := by decide +kernel

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4000000 in
lemma block_1 : checked 1024 2097153 2048 (blocks 1) := by decide +kernel

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4000000 in
lemma block_2 : checked 1024 4194305 2048 (blocks 2) := by decide +kernel

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4000000 in
lemma block_3 : checked 1024 6291457 2048 (blocks 3) := by decide +kernel

lemma all_ready : Ready 1 1024 2048 4 blocks := by
  intro r hr
  match r with
  | 0 => exact block_0
  | 1 => exact block_1
  | 2 => exact block_2
  | 3 => exact block_3
  | _+4 => omega

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4000000 in
lemma adjacent : Matches 1024 4 blocks := by decide +kernel

lemma first_seed : b 1 = seed (blocks 0) 0 := by
  change 1 = seed (blocks 0) 0
  decide +kernel

lemma sample_valid (t : Nat) (ht : t ≤ 7347992) :
    b (t+1) = sample 1 1024 2048 blocks t := by
  rw [Nat.add_comm]
  exact sample_eq (by decide) (by decide) (by decide) all_ready adjacent first_seed
    (by decide) t (by omega)

def tick (i : Nat) : Nat :=
  (0x17f000030cf000001530000029a000001c600000329000002740000077f000008cd000051be000004a700000524000002f500000a4600000225000001c10000031200000254000016e50000028d0000016b0000042f000016e700001499000036a60000055100000c5900000b27000015dd0000011a00000428000001d9000001f9000107f8000001f5000011af0000052600000776000095cc000001190000a4fa0000019d000001410000025d00000f2500006b0100000e8100003422000002f000001ea30000025b0000012a000006150000cd8c0001f0c7000075f70000019400000817000001180025e3ad000009c1000007a10000029d00000305000019bc000001b3000013df000064e90000027c000001140000013d000007ba000009bf000004c10000010f000016090000026500000408000002fe0000024800000179000003a80000017e0000062600048079000001d30001fa5a000001360001a4b100000200000000ef000271570000083c00001f1600260d8200000117000015e1000001a800000163000001290000017300003bbb0000016a0000063000000140000031b00000033900000c1c000001970000563c000007e80000301700006fb30000010400701f18000001de000001aa0000917c000000ee0000093400000916000001080000101b000002d7000001250000073400000cea000000f60000805b0000ad9300000191000019f7000002800000035a0000018f0000022f00000155000004d200000250000001fe0000308c000011a4000001650000018400000c6f000003c8000032170000018a00000101000000e200000a6b >>> (32*i)) % 4294967296

def passes (i : Nat) : Prop :=
  1 ≤ tick i ∧ tick i ≤ 7347992 ∧ sample 1 1024 2048 blocks (tick i) = 605+4*i

instance (i : Nat) : Decidable (passes i) := by
  unfold passes
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_0 : ∀ i : Fin 16, passes (0 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_1 : ∀ i : Fin 16, passes (16 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_2 : ∀ i : Fin 16, passes (32 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_3 : ∀ i : Fin 16, passes (48 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_4 : ∀ i : Fin 16, passes (64 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_5 : ∀ i : Fin 16, passes (80 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_6 : ∀ i : Fin 16, passes (96 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_7 : ∀ i : Fin 16, passes (112 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_8 : ∀ i : Fin 16, passes (128 + i.val) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cases_9 : ∀ i : Fin 7, passes (144 + i.val) := by decide +kernel

lemma certified (i : Nat) (hi : i < 151) : passes i := by
  by_cases h0 : i < 16
  · have e := cases_0 ⟨i - 0, by omega⟩
    change passes (0+(i-0)) at e
    rwa [show 0+(i-0)=i by omega] at e
  by_cases h1 : i < 32
  · have e := cases_1 ⟨i - 16, by omega⟩
    change passes (16+(i-16)) at e
    rwa [show 16+(i-16)=i by omega] at e
  by_cases h2 : i < 48
  · have e := cases_2 ⟨i - 32, by omega⟩
    change passes (32+(i-32)) at e
    rwa [show 32+(i-32)=i by omega] at e
  by_cases h3 : i < 64
  · have e := cases_3 ⟨i - 48, by omega⟩
    change passes (48+(i-48)) at e
    rwa [show 48+(i-48)=i by omega] at e
  by_cases h4 : i < 80
  · have e := cases_4 ⟨i - 64, by omega⟩
    change passes (64+(i-64)) at e
    rwa [show 64+(i-64)=i by omega] at e
  by_cases h5 : i < 96
  · have e := cases_5 ⟨i - 80, by omega⟩
    change passes (80+(i-80)) at e
    rwa [show 80+(i-80)=i by omega] at e
  by_cases h6 : i < 112
  · have e := cases_6 ⟨i - 96, by omega⟩
    change passes (96+(i-96)) at e
    rwa [show 96+(i-96)=i by omega] at e
  by_cases h7 : i < 128
  · have e := cases_7 ⟨i - 112, by omega⟩
    change passes (112+(i-112)) at e
    rwa [show 112+(i-112)=i by omega] at e
  by_cases h8 : i < 144
  · have e := cases_8 ⟨i - 128, by omega⟩
    change passes (128+(i-128)) at e
    rwa [show 128+(i-128)=i by omega] at e
  · have e := cases_9 ⟨i - 144, by omega⟩
    change passes (144+(i-144)) at e
    rwa [show 144+(i-144)=i by omega] at e

lemma progression {m : Nat} (hl : 603 < m) (hu : m ≤ 1206) (hr : m % 4 = 1) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 7347992 ∧ b (j+1) = m := by
  obtain ⟨h1,h2,h3⟩ := certified ((m-605)/4) (by omega)
  exact ⟨_, h1, h2, (sample_valid _ h2).trans (h3.trans (by omega))⟩

end PackOrbit

theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m hl hu _ hr
  obtain ⟨j, hj, hbound, he⟩ := PackOrbit.progression hl hu hr
  obtain ⟨k, hk, h⟩ := PackOrbit.before_hit hj (by omega) he
  exact ⟨j, k, hj, hk, h⟩
