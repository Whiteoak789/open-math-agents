import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 125 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to 9 more binary choices. After each pass
the checker retains only the unresolved boards. This adapts the compaction
argument of @bigdegenenergy for the 279-cell case to 238 cells.
Source https://github.com/lefttosolve2/open-math-agents/blob/f52030a916d7656d2509e415742eed565a74b1ee/proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
The padding lemma lets the red-triple check apply its mask once per pass.
Adapted from the 238-cell reflection checker by @bigdegenenergy.
Source https://github.com/lefttosolve2/open-math-agents/blob/8f2290c13ec0dd27234bae7203073cf96614d209/proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 238 usable bits and 242 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 8 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [72,166) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3fffffffffffffffffffffff000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedecebeae9e7e6e4df807f7e7c7b797877706f6e110f0e0c0b0a09080706050403020100e8e016e3e5dbde0de11314dde21917d7d610dc15dad812d5d9d1211a18227ad4d31e1b1d1c27d26d1fcfca75d0cd76c9cb2620cc7dc7252923cebfc82d2c24c6c3282fbec537c12b82c0c233b6c4bb32bcb530bdb72eb934b4ae3d2a744b73366131ad83693835a63e5ab865a546b287416a3f393bbab14a8147af3ab33c88595f8c848b684e6b67aa45429356924c855071a053575bab86b096919c66976089448e9f72ac9b8da9a4644351628a99495d8f54409e5e4d9858634f52a7949a6ca15ca395559048a8a29d

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch0 : ClosedState 0 238 (0x300080c002000000000000000000000000, 0x5df210000000000000000000000000000) :=
(br 148
(br 68
(k 7 11 0x1806ce33809ea4db78a44d43b3dd803672cc169e011ef3c9b798d20ffbb313844d671481d67090ce4ff6f27452ae5acb9580326d7ece024d936cf76f26796ede030c403734f1ccd20225804062595b386829f101ae69635084741fda4d76d2176f63d4b0f474bb696713)
(br 80
(k 7 10 0x5b826725dbc80267832dc061f5a802135dc1b883fb13ecc799f09fe83bbab079e12247a5a5aeadb802671f2700c5687c4ce409b38060c0133bcbd82cdbb7804258f6dd3c1e99d3c3d33899c826f209804cf063c5647e3d024963d67030d)
(k 8 13 0x12f12324d4679719d1afe2eebc3fbbd8c26ac747f188041f617b184620b5eeac525c875132e0f6dc3dad7f1103fb950bd8cf96a8b6242d2725c527f1f571642b67008f4bb1359ca261156ce614bc193f427907772e0ecacbb83670ad0603da062f6b63d2acf60d590041367b09072e672bad02db349ad4b541ddb48af552d88daf931d0584fb1052faa49965775e221faacf6dc6100882559fda4ab3f96b3802bb971f77)))
(br 162
(br 94
(k 6 12 0xfeef053bdbd4c1d2acf4b4b90582b5352ae47d5cb32bc6a7e55d2a4ce9528f85095f4b1ca13f52a4c2c59f4a95263a108fd567a0e184f2a618894f3560d73)
(br 82
(k 7 12 0x84108a6b91583f66c092ca680f7f1e68d57a33e0a2de6239bc8224b8a14c5a66778dea655b98b60512029ccde097f3443e03f45fb811aaad260e02268961a1fc4daf0fe879ca73210b2ed663981d64ed568484b5314dbc4a3fb98124307e91cc0f4a094defe07938d)
(k 8 12 0x4453732b81f9e8395c2d0c41c44010b50c435910c021a0fc1ca662f61fc344a3189164576a9c7123d67c8ec3f0f5563f916bfb99ffc3116e4b635f8681fbd87c16ae25b9848ce5fac8023b0edcc34671eea4c5bc18ab8627973c5b903f3d5303877dca99721f9e968311af48934304dc8b41dec0267bd2a67f0627fe90711a1309b90c2133d3f9688a89d2b71fc075ce380133a51f31c7f5552a4e24d10c63402f6129e44f8ec2404898d7312602a26978c04839fc449a0a31a877f2b0b41)))
(br 85
(br 99
(k 6 11 0x1e8fc810029dad409078e0e77a52bc9cc7439ca2913294f2206947a3a62a6068f24b8fc7a1a964e94c241d5973)
(br 67
(k 6 8 0x16a5c298780f5d929fed5fe3f85277e95f20e099ed08314b92efe221ffc0f9773830f40d077693bd259d680e3d534f)
(k 8 13 0x7c72b002a279204376c3106d285126d093d0614c1d5e3a1214f4502b32cc3d8117f9032672812e62f920409071ed083aa32843bca27d942298e94d78960381b5fb609958f261bb0f251079303e537f0a6fe8114ebc74243fa1e0573eeb338680d4b1580e7f090f36c5629848987f093c986ecd119acc38a22910612c53b944075794878e69607e4afd11985109a10244fb39c1968c23fc18ad0fbf95a0912671fc2415d08388629b25fc2b29af1d8d)))
(br 99
(k 8 14 0x33d843c2618a786727010b24e299e9cc312c84ddc2c84cf4bf63fb1ccc2279643fe44df8e67e1e56ee6309e4b2a78a0e8f20d730117c8560ee73e95b94d843c4307868c20d3c8e61d09130341276cd87fd53988620d3c89f7d6021f8ab733513acf38860a4bf628a79c2fb610f12c3dbf1cedd8a15948996e830e83aa141d280da87e28d56224e890f2612adca1342f6138d409a11d28c25291a8ee17ed4d843194899e825c186984c51bd8b061212964e42979739f)
(br 92
(br 150
(k 6 9 0x49aa433ff9d32e4e9fd04208732faa3f98a1e86ee2901e3e7f1fe0c7fb71640f3d392d0e66f432bd6a3d2d04d2e1d93f52dec5091d)
(k 8 13 0x3183c9e14899264d99cac04e35aaec17caed3c132b3119cab1fcf8ce2f91bd546f0784cf4670be53eb52b36c264683e0e4c340267a9b6e099c8973b8a4e4148629c0ff4684c7f6e72ac7f3e932b0267a1899c875f8ab2315dc3a20a5c390e6dddf544fa3407018324c276e3fe2969077e1ffc8d5b8eb150c1f292507f1d6f4b92e5481fe23ae751ace136f830ce1a15878ce9e0109a893a2ae74a6af1dc509))
(br 78
(k 6 10 0x184189582bb72507c33b1dbb09e5042d1e41c4a3a014861a21ac9c63d2515ce31eb1b09ffc16a98c2257739e28c50f5dc3c5a99c058a29bbb48e63d3f97)
(br 113
(k 7 9 0x1a25772bb48ce06a1851070108d2759e8505840701cbf63bd698a6f53317b204299dd9dfc12c6d78670fe856258d24eac1c74418480f0903ed4691fc7d56c567612ec124a03ecd023f0d73)
(k 8 13 0x14c532720c5fb0049e13ad294724d3ca9bd8ee57198430d10d64c201073724d137b1f1dcf6293d20c5919c1eb71fe0c376c29308989474332987261129e49f63ca0c25aa129e41b6a1f93b567ae6234d503948f8b533b08a241097b012b561129e5cc04abe400848976c28a341e9474ab03cfcf40f0980419d55844a07bc8b920bd9cc3a0ef184cf87930bdd981e250244c4b01b50244a0e8a5e46761bbeba1))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch15 : ClosedState 0 238 (0x100200080c002000000000000000000000000, 0x15df210000000000000000000000000000) :=
(br 80
(br 150
(k 7 11 0x1f22bdfa083a964e875bc4b19003779995c71c1e50cca15700dfd04b112dc6641d259563d03533ff8069f86411c55503ec07fcfc16338ce1b8a0e8ca5866410f8a641793ac1e670d0197)
(br 159
(k 8 13 0xc4b3789686720261bc1c518cde9f390378a0106c64162e3145f20cd998b7600d0e7c163fd331945f1a46c5c0b085573e0682304f78a60803b6971703f231008181b674b9cdf81ca1b2862060112878160c90c6703f2be3183f2679f4b3919c0103efb43fb2c6ccf176af82d3f8a789bc671fd98a6737d982c4b31bc486be061a31b6d8a3113ec505edb38962585b150cbf2587e0b1b9783)
(br 96
(k 6 10 0xe27ff0c8a13ff98b62588c8cda19d2ff9620082c7e7ffe30a1179d1104339c70020fd1f9ffc219c999b6119d3554c5a96a5f433919b901a0feb1ca67e0d8582f8a1ffce2530103672171997)
(br 168
(k 7 12 0x4ee083a0e1fcffe00cba181fc839560605cb8740105996776c230e8fe16e08163b2ea655807de00cba0982588387efe6081cff3a221e93a1def2d80fb25c6c02037f19011550dc1a0fb25897143ff88d627e2c784c10eac7141b1b8b80842b108ce9629d02e83971d1999)
(br 69
(k 8 14 0xcd0344a4180dbe7c034c96cff8a6a87ff15f2e56a8787f45387108261b25e68581f9738479a3b1fc0e11c1a1847327e04ce634130699a871b00c03628da18c4bb2ec6e5c17671900fe52c4c3ff928ca1b03edbe7c3b0448cfc14c4d2c1fb78722e36389285871138d10e860d99dbc339c898ce5d83f2671b171918c0667c75623be12ed3e0b7905fa191d8b80b7f4018c8993f4681a327603f55766315bc1b62928a61cbd89872836286a8c0d679f20c1b9a3fb)
(k 7 13 0x18a13e52c82195bce70362a9b6c069fcb8fe97190250784d2c25d8a19c92ebf2752de506338841b5d83cfd1a2e0760c1b1719064b13ff8332f8a41aec1e1ffc9626252ec64210c8b896088646c4b8a3fb99))))))
(br 88
(br 85
(k 5 10 0x1343f7280942509fd181a010d92dca5085f39a03934fc6183c3cb9028d438a6c13f31)
(br 71
(k 7 11 0x200cf91a2ec1dc49f00a340c9f094036abfbe90bb67ab4b81f463a664d47282f9ab0701ed0ab3d40abd34e5572ae64344c4ff226f282fdcf8077617cd583a985dd5cc956a6712ac8655a9a440f040ca1a8c19975f)
(k 7 13 0x9764f6290c03da1a92e433f24d769fab1b0fd7c26e384d0e3b530a66a518538d35b92bcb907ab0fcf40c10d2e0e7e2ac1caba58125cbb010950c9c03f7048d992347e0e468fe04d5c4310e88641cb92ea64e559565a7a19e045aa7c6ca65f2d35190ab27af0d2ab1d8113ac3ab0c52e7e7a28cfc9d1442e3ff00462f756970711)))
(br 92
(br 82
(k 7 10 0x156ad27556e58118c53c518b95575e2aebc17ca8dcaab81ef0efaba1234ab72ced792ea7823454d46e514eae6417caac8d68a98168daf0021b6f06c023218c37e82827e65a5690226de19519d7f)
(br 77
(k 7 12 0x43250b5cacd043f733dd85f35655c699972e901d943e4be0e383f969f82af2b3c6d792ee5395fc7f1379684614bb2a9825e086eac511faae8c510b8081f60e380fb72d08945965619d)
(br 79
(k 7 13 0x11a09f69b3a029a44de54307f3607f59c1e4cb481762a6f289a99ab0105c82288cf1b17eb05f0c0f2759d2e8ce519253619edd29add608ecb44ca885e7584af1d8aa4cb0c6c022e0d9c80a01c197)
(k 8 11 0x2bc17ed573a332aebe042c6bca67e0e2acb57274a98ab3fc6ae5a35e01f756a318ce8a69d266bf96843f2c44d517f518c4298be55e3f972bc7f724ba8dca14d9bd23f14d238e48abe5fe849d4b882970787f40c45f33b0e3fc68c297cd0b52eaf30d933a7f0216518a6c21fcb80e5781cfec469558ccabaf157823926a9968d25897697564cd184a4b3105c4a6aa6582964f84269130343cab6751619d3d))))
(br 96
(k 7 11 0x65c71fd4c03e3abcb53ff942e529cbe09424bb29993806651fdca97a114cfe323e0b86406243a1e5194d0067ff00d049d192b00226db003caa3a112c066372f6608821b12bf861a5b08053401895fcb1070068219532b04be543518c48d01b907ea60fd4c3fc31b09d42c31729ac1534b970b)
(br 100
(br 85
(k 6 9 0x1034a40abd4c3a4754fbc26a989781a5d5103de18958a630f7414538127cb821974d070143228a980651ef19c5381308421b4f2b0ce4190d3c1ea21b9703d1a214d7f)
(k 8 13 0x99529fca6298a65a1950994cc46865fc18c06847f186940cca4c9fc64cc7c50aaebcab3b2b44227aee854ca3142a6fe10a84d46558a86ac1fd4d8547a33e5086231b0b2ce80714dfe85631a5887f53210db537f03d080899352053356265de6a4cbbead8d627786b332e4c8e141ed95e86631fcbbc07f76d4231537f191d355320cbf84e57a04d499a1ef2c4423fa668440eda6466ac18c09de9d0cbf8013ff94d3a1999b903b02af2b56daa3893e014681865fc51992b7b))
(br 116
(k 8 12 0x19c022e3fa8bd82e434b80474008e81d4d1563f7b2ac74f4b40c3180cf5823142e02004624f3ff8189ea2f617ebc53c114da2014ea35fc9d144051a0e3b420e5038dcbe08de514f8a78a03e8cc5319d1d650a61f3b00128ccdc8569aa6f282e033f862014d2d7b03555a9c086214ecc2f967af0d462015b19c41b39bf467bb10e35fc57d591afe46ab4d6647464313f8517f2d00c2e51077284f3ffa5f04e56092ee5070a62f92044f26879024d670feb34af8d7f1d0b)
(k 5 10 0x1f9e9d831da2a51fcb942d4c0199c13953250a985105f2e54b530b284a153011d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch33 : ClosedState 0 238 (0x1200080c002000000000000000000000000, 0x10015df210000000000000000000000000000) :=
(br 150
(br 76
(k 7 11 0xaacd0f43aa1633350e1615e2e2dc116a5afe068ac2baf1fd82a7aa2207835765a97cd47350a990826e9dbd64f72dd7ef710cddd84b4d4f1c6210a7047b4e60a587b28cf59278ce4bbb2d43e02322082cb4a6c1ecd0bf6cd07f59f1c7cb5097044b67b389)
(k 8 12 0x16383322d02d4c9c0c9954c7c190fd4e242525d2812df8641f01892ec2854c8404015d8aace323a2991244b3886942d04af409323a3f96a5a173280b809987f6baa4e01e812b9fea82d3fc10b4521c8645e647c16e081a2d29ea84f07a8ad466fe13c1ea20a43ed43e07aecce64f420ea994411789110221a0a69c9e019b1d602672cc825fbadc61a9eaa022378521fc6cb4e27aa8056429998ce3e6aa08cf677600d2d32a9e0866b3892b9c22d1ceb517db340452e698c1b8a199918c1619d54b73))
(br 138
(br 159
(k 6 12 0x65669305a58680b4b2b1b62e191b00e7e0cb48849410a586910a5a194e561b5f10c3605896ee4ade44884db0b2241621771dc16291183)
(k 8 13 0x12c69a729f3439e9ce74b43eb12cdb1712cad9c3429c95bc25106ee96058469cad6487378db43a0d7cac79bb8440385ed8b8d20962fb3dfb54ef13fb525096d1bf14962713f0d2e2ee1f8882d6425da823b51738c9402e0d9c83e359191b04296d112c2e25a4c9542119cd8d622101fe430b81a5912afec44fc531327a225209684172c896240bc48564b811110bb9c628a182e79a94980a17db1c636b241958c1db2061c0d3c8bece3834b3ad06e3250b0f))
(br 159
(k 8 14 0x1626517caed260b2f8293bd581fa05908fc7f60fc2ecc0d12cacc407fc1bc63d03484b36701fa2102d267e0e1e966ce199048483244566241ac836be170705890044a03f434028bfe07ebba882117c943760b3312617c938bf420be4c713eeec055f499f842449f858383f9b14d320a0759417b61641a253f730961641fb367334aa489e102b2bbd9e0806b9a940d0c8949c5f2508d22127bb2857c210b153073f0b03fa39b04fcd366ae31829d28965177c10e853773d652ed660dafc48349e8d87a674b1917c27bb210a6233f0b4d)
(br 135
(k 7 12 0x1b06d7cac158369c111b171446202158561a4b05c73191b034071b5d928622501086772b0ad2c1705c646c1099c343229988082c480850c1e642b5322442ee3b8047e22108a64890c1cef13c20445c0bf54cee112b03462020b8225836bb1712c344b1180a683612d285289c6c5c1b00897148c2500a582e0d8c9c644d49e58a4b763b822b1a91dd4aa1052b57)
(k 7 10 0x439ce1e3c8059d764cf18025905cb21e4482d9c33bc966ed341b2c82b5f2c8781a596707c0fa107c9a0f3fbb5704307a701e64a1002a6169a1ffc0d2ca988d5c3383c3407a192d64435da0c04212589e10ca3a50919c66710ab82e1086c2b6707869269128808223ca0c5f600a19dd641c9b0343cce00964730d218905)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch40 : ClosedState 0 238 (0x200080c002000000000000000000000000, 0x10115df210000000000000000000000000000) :=
(br 148
(br 150
(k 7 13 0x19205168a2147bd8c5f2585c143fbb97c3ade014cfb3d0f775de3d896efaa7f0a27a7b0fcc968882dbf1fcb66510d458c594996ca20a16d45bd0431a589672e64484d0bb4bb8379b67aec030bb38f8aaca19d54434b3957)
(br 138
(k 8 12 0x27d9e066f13e66873d93e1a267184616ed818f46e1e22e7f6a366d86f1b7b17c634b0d4f1dce60f9655c2d0b97c6a46520b5ecdb7700fc968944d6f0b415fc445914ab8fe892049e05db06eb25b5773b705a6911398e62d5cd32ae9601512232601a0cbfb61b84c9e43b34d23621fdd7c8d0c0b93caa02ac92c44409569e5a12c2eee0bb62a9640bc093e9e05db73164aa06f7e21cfad5cd2d5caf50a0417c82f98150b98a40be54c366a0293ccf9927c2f981ab2367)
(k 8 15 0x5b0a55c25b3aec11a18ae23671b014c6571199c05340105d9c0280aa24b1a46edc860280abf512586d9c08938081b67218048d3412814ee0b9348cd4e7123389a7f4307db6e605c7ca41a5342e4e1f0157370f60ba083a23515b05c17db32ab8d2219f99c960b808ee1d0d217c8fed3e7a0b1a4ce46a29a9e01444e6074e69e05db0a29eb600462471214cc91d19d7e6aabc7a1f92ddb136cf5d98804b94494d0c535793f56ce469a1482d7f188a6440b1fc9c3e73db5703)))
(br 140
(br 88
(k 8 14 0x1e40b572d8e116d19474a28f845c50d1bcc4803f4d542ab5ab8e0896250961e4f01d7e841fa1e8c3f3b9ac48ce3ba18a4440149e0e25290b390520aef2d81721938d54a7105807e9a8f4b4334389ea200fd35a902dad0e09023f058c452ae0df8431009685131102a3574a3a5525727a589ea2861fa341627943d2c101172bcc3a1559420fd29071722fd38c5f17eae52c8d304045ca3c58903)
(br 96
(k 7 12 0xa3001270f82c9f6018c5460589d4afede5a1fda5121f00dec59184ac2d04371ec3e0b031bd8afe3102e8ee434c484116bfa8c9c9d0b2ff6617625a9c24316994c761894ca4fb6105c9950b08d23f4f3102362b7045bcb50458715fc12c2e7e220ba37704a7132d980e6392d0a94037b30c06070fe842c5d838c2161b9859474a9b1c2ba5031f29)
(br 72
(k 7 11 0xc60317288031c968727ff1827f052d46e4f4d0b40d442a4c73a9a39018b81715a687a7b39374c34d0329110062200c447d121353c4d158185a08fe04b4f71e10e29ea2144969ecb825b80a2b5118ca13727b793a893898cca969a449945c38886c6654b01ebe32ac895bc65173977)
(br 76
(br 168
(k 7 14 0x6096cfeaf4498a6a139a47aaf304d51218704fe09e7a555116585346f39111849e162fb029c91284f5128584b704c350894e42589b1096c51a547042506da8b20d129cb8810584444b6e2de283707a6a8b18c237944dc4b087825b514f65)
(k 8 13 0xb82e07ea64189585dc29f8232ada240f13c290f17d9958427f19344b39097827f448551128f7a6584259c85c0789a394b17d87a2183d442362c21f92d0a2778ba696c06fbc5c96724ca244f3fa24a1992d0ce2ec528f7b0b187170a78cab67099cef3701f99d07fbde9e9a1352c08f7d39cb7828836a5c29e5b3862407d18a4e438c3c97625db289ebba913d76c627c1e1a29c56125))
(k 8 12 0x30594c10b18216bf94818660c34a663e0b1ed6c031982d037b00c7c030b7f0ef6101968032b16bbc144b12820fc1c96ccd08afa14085932378b5fd824c9d2fe05f2706842cbfb282d7f4c929381fc08c3c9184b6bd34c9185baad1849f65b82028c23925991f0b43f4e8feab2dc11bc6f9d30ca40be183fa34b2d4d0de259d2acfe5a264b4a4e4997782e29c90a4941ffe65de0de858c5d8b92c1e1f90a2c50f258ffe0a0dc3d8a4a5ac27a1ffca11702b2417258911)))))
(br 152
(k 8 14 0x572646f06a086fd5f81a5a431488b09765d9650ca330bb8b651ab947122d8e307dc4b0a0861270da4c45945b3089e2181e21070509f27550426907868269f4db19e8fe9993611114607e878fc7105e096c8d4451a590c5928cc2962b771265a1bd6f3e4b1dd65cc499f82c498b92696ef4658896ee6524c774b2d610aeb124ddd2d0c0702dfd32522212c220b0161eef4608948f2570afd69605d4a1919c80605c3f2303ddc174611816ee02dde0c039f4339db)
(br 116
(br 138
(k 8 12 0x2e4ee2d1e4a7018bb9816032300c2c8346e067ff0566a15b3a89ce0190e360587d18a70f2786c06e63ba3416ce2ec60889ec6031aadd03969a81701b02ee0e5704416a123a31646e1b834812303278330d99c07ce2ee69600c3473792c8e705b98e73a2e4f943463539918594b39cce2eee0a3180c4f86c061a3703d7cffe34816e6791b97d2c328cec603ec961bebe70c74fc605afc0c5c279681c81235143)
(k 7 11 0x142e591640c00d8c0fcb781486be014dea603d598a7857632181e9f0d8290e69551824d2bb7b14871a6e195bc338067c558e9a79d8c6932ad86f113282cb69e0a4b4a114cf431af40918352d5b09edefe2fcc48610d3c9a020e06a23287e162b81d0565370defe408380e29a84bf2852c1c8d3423570966f628e89a4629050379))
(k 7 11 0x3982c0092d5cc2119fcae0600742469af22b80e01abaca4d94231260e0a11a0e4606615118c9a39ad86e4f13d6c5b02d341400ad86201073f81a882848d340de43f9ffc3fd296d44399df54578eadb2b08960312cc203791e4b218a78aa6e398a46206088a482044b74e5577616516d722b0ac1f20d955dc551114246861198487a30233a7713a2ea5b9734b39576f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch53 : ClosedState 0 238 (0x300080c000002000000000000000000000, 0x5df210002000000000000000000000000) :=
(br 95
(br 67
(k 6 9 0x1d178434bb8a8c530d83653135127c90615d922d1b2989bd8521d12d2e1da312f061d710a43a6a0e1722b122f25caff07b3)
(k 8 14 0xd18e25a759278c7a31060e6a020f33e59a715fe298bffdc07011304c147dd3cb31aacd38b34f2709ebfb31c6bee025184f00e1a0c4ae21305912fbd19fc5297b301cd46db404d4e9e1b510d504f60994eb25385fe274f03fa17f8dd9b48a27939ce33087f630f58983fe9e906e2419844c5f6289e69c5fe348b279e720c4ae2034f209eb131642579a71b05dc183b882fb53bac4c1d1441cd404a7270f002e201c04d4591b68603418682a3514adc969c2c8969c17d8534e53a0fdc5fe0778d060301138d))
(br 81
(k 8 12 0xdb64970740243c4c0f619d153f009a98e8bfccc1b0bfc2f034b4c7123873a3507d93bd5e1681ce73a509a95e3506e743cfca42d14c740d94674442d2b6e4598a8ec580d4eb9a94334ee182ff1f8c72d77d6d994b480761d381150c561a136713ac3298bec51a74f04cc3298bec2ba70f17f946a729d9c793993a0714ded9c4ccf098d34e620383aa6770341906a593a12e69e2981ae67b59ad30c315301ea62ff3f21)
(br 67
(k 8 13 0x41864818b0fe2641866b4a34bc59ea09abc0f3a0c84f997144b5fc04c19ec20c4c2544745444b7018e4b31e47c1884c3cd2df720681a7fb04a2b0f09d08261cd9a79ffc071647c8b2cd3c3445152099d711e6cc3e5c04d2c5af61f0263e0db31957167aaad045de3dab95a5afe2b8b42a0b4265fd25eb546a635d90d5aa1decf9268754c0cbc034a23b4609b1eb46b5e0ffe1d130bc27460744eb44d0e83af366159a8394817f7a49d3da1c2913ecbfaa6263d89dd22bfd161d53a31cc09a8a1c9a0753351cc532fe84d73c7ad21)
(br 74
(br 94
(k 6 10 0xef0b22ff09f6036d4682d0d128ac975921ad0a72e29f78a90d2896ec9a234f2b0c2dad7f0b3c291164e434436a472de1caed524a06aecef1bed640c5680a883ff83ca2268d2b07)
(br 99
(k 7 14 0x1888703c5ff02c705fe5fd131be17c8e82ff0089e0e8c61874050e273511428d2dbca32b9f0ad9c418689456090352c074df61a25eb034a21cc347506ce02096ce25cf8681a8b418dec5eb056823ffb167c241d1862d444c771992f160779d0d0380af6510fe8e9881a611882453cb95a78974f09a262504ce61a311d59ad)
(k 8 15 0x72ec9e1306c08bfc0d2c8d81a59ad1473a53e39fd022cc48074085f62ff0d87f43c011380f420541d028917f87d5a01c044ead2b8d00d03fa261b81034622b07d10947189868fe352b830ae861ca34b8b4d1c328ce697ad2b624c30af950e3441d8674f2808122b0d65c6c97ad816d324832883815e95498c15c909dff8c7f4d0de1a31b0895143d98f94fe561290625c30ad865f640686c4f0615b0c4e9e056093583872cca2818b6904c098bfc3fa05fe6a04d9b49a2012e6614ba0d6b6802ad8d0150d309ffc024d4bd440d978733)))
(br 116
(k 8 12 0x1122f0830797398d1977f04a438d22a8c06807ac3f910d8a6f8dad18a04c1dc8b43a262a220ad531d69034035ccb5bc2f51016a186b9cbc3998f200c04312b00cfe4a218ac061a7ff2743ffbf80dbd5c778b5fcad1a8f27fe327d95a21e85fc7f0e9e76454599793a09f65af3b228e846ab37f1e49e1dad6715c531ad685ac32f04b8628834b7645f945b5b2870d43dfc0c03e9d5fe1b19c1e8d17f85909b683ace8dadaf29)
(br 144
(k 8 14 0x731785c94c5b5a077b21c3f94e1ecc07351d33a7fad733d4fe5e6600e2620c1e8dec532f0d44d3a676b5cc846f4b85a569ffd2e629bd2f52fe0341e0799dc8181e0083c372ef2ae4e89a0341ae5bc169a44c6409b48de1e20c54b544a321dfc38cec1cb888131a9beca339888ac7b12ee612fd20a0e7bdd8301ce69a39805e90709739f482e1bc81ac1bd8af56bcb9897833c83ce8e6a11390f663989d42af921d5b8efe82518ccb31aa848d7f413486489d690866598fe73133668d04298a62a73135195a273521e91d)
(br 151
(br 53
(k 6 9 0x870a4ad41350a48214907642913d05b4420fa30820f17f87fd518083fb1053eb44c57088530f292bc5201de45682978b082dad92cda44d214fa7)
(k 8 12 0x313f8a4d11cc7466108a47333278769eb46d1fda50e369a50fce438fed34f6621ccc2573a9da4734389c84d4112081fd0f14cae1120ec8ae3ca0b683a434630b14871e69c84629be9c0a4f0458414904cc9e8b22c1a3bc62fb13c0abb0043626fba1f8c6410844ae322913d0473038e81898399980d731d00d73331b53c211da7ad1b41d1390d181daf04296108e8a6d35a261bfc2134a99b44e6a29e347aa08744e20d6b68830f66af9))
(k 7 12 0x8204fdc5fe00d844a07bcd391a07d18d2e202469a49c298703a97113482f03f2a5cb313bfa0806392cc4efeae3f8bc1d7285fea64683948772b41db42583bd802a627210ee111781dbc14839dc5e4a08cbc384b8d41d120389d5afe821b4d21a410feda3fb4d383d5c43a990e5e03c4c6a0e520d41c135321c72b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch65 : ClosedState 0 238 (0x200080c800002000000000000000000000, 0x15df210002000000000000000000000000) :=
(br 144
(br 145
(k 6 8 0xf70773d760552e0a4d3047f11619f12e0a045fc5ec1612687860b7f55abb05014d273471b)
(br 161
(k 7 14 0x3da94e629978a10e8a82f9508a66a29d982e3ffd6b990205f22fe8d566a2a61b2f3303a2a3fab5cc1b1445fd598d54cbda42988e61b32f0ae0866461fc14c20da39d21f0d81581f4a95b6a70229a940e7fad410f742d901d151b811fc720a98457cbfa8a98e50114d84a16c8d52d0ec08a836537f2fe853d9039fc1f0d94e07440bceac44d3785ca25a41ad11)
(k 7 11 0x12e2d1120837a21893e1a1b0fc89d110a82a83060892ea6a525c1c3093434361773330e60d97b481506dceec9759331647fbb4102b2f69040cb838e8a6e6308acbcccef06e5c5d86dfcad079ecc4088466690f07b488beccc614134ac8a60ad4c8417d999a404610bfa7f8120da459008c48417308ac67311849a025933e735)))
(br 150
(k 7 12 0x450644c37978be229609c94655480d45328e52c54770020f07d89454019b25cbd28253ff882156548dd87f4102f3bd392c88c111305de5cac190164427e4ce4b00f38117f1fc858233a79759)
(br 138
(k 7 10 0x15a99481b47c112f83b60fded8225c5cde25a5150a6150cac80d0644ccf6dcc2b2c80bed868ac4bc192fa2b34e02b027e0a9ccffb62612eb38e3f5f1104a521641d832e150325215130a512c15f05917f8a62f9333523)
(k 8 14 0x14bc9442f118c807299100183b048e440af066e5c3620c360597590ac6f488372eb21588215488c10ac1cbacd3d68972b0662a208392f83b60a864a297230037f30d1a0e61e0ed8c1970ad280dcb83b048f4412ed882972bad4500dce489832f4e0a82af2250c8c13110454532376738d92ea50a66612e0ed882972b45b310c2a9100b4f2e1ceb35ab304a910c979f8daf8461cc6f6c3236c0d8215511347))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch71 : ClosedState 0 238 (0x40200080c000002000000000000000000000, 0x15df210802000000000000000000000000) :=
(br 150
(br 67
(k 7 12 0x9f2d513aef3d2916e5f7f930481d3dd78ef11299e822e529e0c593a1927bbaf54e94ca49dc109f2a15989c13531d04c8a29b24f5ec54114984b6e5f0a5baa5024754c0eac54cbe4f922d34292c706cc291f2f)
(k 7 11 0x25c59aa13bfa084e5e0fea6820097817f804bc97150055a01f6631353411d0545e30d0d062541271c5465f14db229b645fe3480841d9ad13110914cee1497869533b94e17f979427b06213210c5a54c547425853374e2f834279a7bab42ffd92b4534ed3b4889e8a605fe01d58117802fe3f8a65f86008a6af2f1d0a6fe2f2793))
(br 159
(br 67
(k 7 13 0x498a652db25c0e0901e4c0729110a31a83c989707290a7048c3d0f4249a24774f629d98569121a6e08dd051c824431aa683c584626c580212d1c984f903908250f2f949784b888a4464b49d192e453520c8620dbf217da9c6d7c508bec8b299ec7b1b2fe9e877a74f4a58366037f47f65fd111b19302d514885ecdd1aaf703160cff1181931315)
(br 77
(k 5 12 0x2ff0717a0a4c6889f6c7296b50427dc99fc8bc16d0fe2f04855076404bfb05a43521)
(br 57
(k 6 9 0x116410260e2208e39228b097050726a0d292e34c58d2227a14ed8823510422860d85f72e0109)
(k 8 12 0x28c27b2518a70c8b128242a3a04d0d46290a83834a99eb640926852a32fc3054b31a978e83d2166966ce68acce23525c2acd109e87839b204934a31497e184a4d0487a2a3a54922ce0a9088229d907f717f82f9498117f6091693076d01d86420be4226385f386d25098fb2608bc0be4f454748b0bc952f861b52621c7083b22117c83abfc14a4c1c3d498a8f74114ec85e498a9082a1297b48bfe9ccd3687b83fa2a224b948d1f707f50764598e92e931eb6c1386d2361792e910730c716685241d9105b41c8c3899a6a0e2f936d807710901))))
(br 141
(br 167
(k 7 12 0x29af10441a505f050183c9982128391807b6098db2b09f38ad1af38084b68122936c53a511801e70941d912e2f83a262a220be22fe1520c3a0e0e97c986a0a8e80abe158065ca4fc15528157f17c989ac11795815130969)
(k 8 12 0x12cf9b66db78863210fac6d88d0d2e159b1729446db0fc4f264a46bdc434b8070602f3cd95a290621d382a8a02e68562541fb86da1f3f5804f3b6884e736d17367ca720e8c21a0e8c49a19821583a7c71c671c1d18061785583c68a0560c2f608578e9c9ce34b81f97180c2a8609e79b0126dd675812cd369a53f35a6d8240915f702215933648c15db15d394e04fb8dba90640c5483f213cf36eb00c6d1084cf8098204888090714ed80a4984978a608bd8328393153f13))
(br 144
(br 114
(k 5 7 0x687882372e17c3ceb7b89a1826ce3891641350a682111301)
(br 168
(k 7 11 0x17844fc4a4b8554651b38682aa3338da21e69ced2be3621842412c40e2f3f88d18a61120cb81b1d1bcfc0d27150f0bc82208ad417f67041117f430425e07888368346066693d1d1827f2d4e9ea9d168e888a89826690da7c128df63613f711746717384c3c0dd182b304445fa6f136701)
(k 8 14 0x49716a6db12621a31a804bc130d89c14c4c84745425c9c3c261b30c0e298e80a080afb8983c208444d9c20f397c670d146221a444544eb45186886a324c3d08bd8a8982a0aa0c3a22518262b161e7e209da860881e82e31b7ce0ff85c0f0deb76cb9266ca0d1826ce04da40b44c3e09ce88826f67e348be3389888e8a8d936351040d1288d18db630ffb3e109a7ac6f05fb0fd37ec1ff23e59c4ca326d3e07f586317ea7cdece26dfd0181)))
(br 138
(k 7 14 0x1b637894541fc9445b621c584a27094267e2a09307438b6d8133f15dda7087169a09893070f45693469b4d217f88d387f4b854443349838dab42306c7b131502a1e1ec544e2cfe0477064ef1624d86868b128648c7f03ca42b971105)
(k 7 13 0x2525c112548847c78206c62258782525a2ae42997dd24e04fc569c304fe2c2bdb5b246820262256290264682ce9a49a44828b3657f215bf92641810a72e25c5a4431c864d07742300213079304a360b87804267e2a1076493149f9863f138ac84bc2314846829a0a488de4b1508c82118ad38224181104109e88d262a0a0461f804b76ca4db5280e2723414d03))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch84 : ClosedState 0 238 (0x200080c000002000000000000000000000, 0x4015df210802000000000000000000000000) :=
(br 152
(br 77
(k 7 14 0x51832d190abe245e2191346062264c7f2b2269584f53fa9454120a8248bc1104ee433a2384ba2e892e45ad09f6e26a801f4a0a1872ef4620a2cd5b4970a8970ad3e8ab4097115e8f644988eaf9350b22fb15f3aa4ba19de8c841c57308fca78d1f00944a092e610eeaf9a3576d117820aab9f8fead69b3)
(br 82
(k 6 11 0x1fd38a841e189970528b498392e65411262666305b4d23fb34708b15e094a1fd98acba7889609663f528acb882cac204566070f198342b4109)
(br 72
(br 144
(k 5 8 0x2085717118171141a301f4671312c50c3c9ffca31701)
(br 138
(k 7 11 0xa34fbf4187aa30f04db222c689313112213d17d878bfc158989e15a2df91706368851a1b5a0a6445609c5a4c15a5d5d16936d29446db0a46b271a31c46ae29d9a711493a70544c5709d19461fd25dd2db5288c35936d0f446a5d91b0a7548aa44a4a3399272f1225c460449c18912949d3a38431312f4f5aa329c430d710a41597b3573f)
(k 8 11 0x25cfdc215818499f8ab84070205eec49b692e43c22081c485630e5f842ccb85997e1b71c6e1d1508b897e15d87edb4988f8de55c3ff995220a07ffc11bc0c0fcdb66a9a717911b4425b85c5649a282b49dbd1ab926d910966933f151c3221b06caf065d3c05e4f6c28d06947e044fc6c31c6a428da71fc9b2853a0cfc6c562cd067f272e2f9263524c527ed92a4ee9f21a79147)))
(k 6 13 0x184126c8367e72049a43930825b51a3095e3d0ab04367209831829e61355da15608f4e4121f3a025fd0436898f4cc2b8786dc6d38ae7e720045c243d25c7ff3f611f))))
(br 157
(br 82
(k 7 12 0x36de432159e46710868c541d18c4b2190ba782a268cf041b498429b2b074719c89269085433c161970421a332086d414d05f62b36d0c6fb0cc8220a6f39a88254c08ce0f053091c8b2b4fe829a2604c3c108298434d941a309)
(br 77
(k 8 16 0x1e671074e9e4193d6410a0906d910838d2210da6a382be1b6d422e05c1c174d4702a6da68ba78c36d87e4414f5081c88820bd834e41c483ff8b71db26db6904f61f57105368c4137986a1911b76d1de4142de827ff0534f45a087c01a0e188343223a54a8260a687e5d8430a09ec3e0199c429a32348e6428b0fe827b0853445b68af9210735104ae612693c736fe84dd521ddb89a23087e516a1a309)
(k 7 9 0x568e29e569c40c0be1a6d4346268c847830b856175708f06548b8a88f832e065ce17d95a7151cda86449d1987c7f670a83f1fc1976109b1a4bac482da278fe734d7131406170b4463fa0a6898b10f3080c1b17a309)))
(br 92
(br 167
(br 144
(k 7 11 0x41102be712c482fe8600c1d83190e49d274760dbc654b00d827f0e81f3b8a1983d0613171516441b7e4f420e05b4416907af817c30fed58183719707e66d68995abe1fb88f5cc2580c348200ab32e4b19dbe0c2caa79c57ed069062b130f1041e8317a3)
(k 7 11 0x4f4300dbc15055f15c19c2b061a0a20c353c59479709e1705c0f0c172cb2c88662f0a886674d04d1c7f489340c6434c1952130f0a93fa719d34a31534e7a130f1712e4609c9883970999d2c0ab499f6c340aa582bb6068ce4c5f2313c9a7a320c87ede4b1bc0a1e056a54e051714e053f5f0f5a441d4866830522c6683a7975939))
(br 162
(k 7 12 0x1ade25882860b82926416f6505c174b08c4317db379c8fe4d04c433304cb2670d0a60ce4644d0349a2fa8dbc0f172d07c0e33b9118728abd934663ab128c2ff139467fad410913c1e07a9c4d1fd071e6c07199070c07d1817d879e97e842920b285207a9dec66413191)
(k 8 13 0xb20286cb856338bc881560cb82a4d191469a1fe0c8a78172fab8b20da30b2aee603d7c33a183c9e1a15a0d665c590c8861a10e9c1a2e2a726080f624d2c497c126e28154f26c18670d165bc41afa8c3c0ffa789d3d8aac44ce431170928c455195ebe4e9e8bfc4687fb5e6af199cc7c11e8569c71519398e7392215a7591e80d2cf3a8cbe135a15d82159d2749dc11f3d819574d3f61)))
(k 5 9 0x1bd942a3f8cd2605c1d044179db1121526ed8c81ebd81c9a4293054cc4d4109))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch98 : ClosedState 0 238 (0x200080c000080020000000000000000000, 0x5df210002002000000000000000000000) :=
(br 153
(br 148
(k 8 15 0x16fac5b1b0c2b69e21c06b700d0c02259445127f965866c00a6a24015718a12c3d62b8af955c48d9bec513ac519b21105665bb21fcb41280407361280fac151b830689b1530a8c988727f96e09407b687e231506b69315c4306a6a584dabdbeb1bf26fd8bfb17d8b616aaf6c9fe376a2c89fe6d8f2060112f58b7153080c4a36d9fe03361e55c014d1bbb0aeb62baa81a51147540d2896ec83343c490e1f57155841b4dbb67)
(br 157
(k 7 12 0x2522c2a2505a067180c93eb89db7905426a08442ade20844bf15250549a03db511624ff19c5f65dcd882231091d621055c46078605f3124c96c39120785b364f03db1fd6e10a26958260d892c884f2695fad5a2b7ac44d9213055b624709)
(br 76
(k 6 9 0x44946f2a8de2204442966f2539084254791044427f11c426a22c9463916111c55446f4386caa0aa88ae4310584bb152565)
(k 8 13 0x8c65410ca2a32ed825230e3288812916d882caaa0e50cc21525055410a24b61398884822891a9cf6c08bf882893530c88ca32c384f9105c246c48c48c2222100b7ecaaa3c84211394b014116f084db1132dfa88a882b710584d5328a81688b08c611d4b6c56fc96742504a2a2ae24572680cb76de44710ac422126d8442515650614b8b18445b65fa2c47091e4091b2d328aa8e28ca32a1b6c33aa90c246516c574b89088464db1bc40e440915edc572096ad9116108c12db43258d))))
(br 65
(br 148
(k 7 13 0x15398c20d8a8cebb870724d1b068cf062786c8367ad0e41a7919e0cb63c6da99cc1f168a8187fc672647a9e12ddb880a8347f63620466830ff903e2ce4b8549b33c789713fe6c836761bb5513441610f63c45b0ad8612d0f8c2b5d55715b56d52dc55ad13c6cca5a1f1545)
(br 76
(k 6 9 0x23c342e2d955844a408f55a27d8613d094c35a8a5a288724ae2128a2254f054bb22c3894aac2ca1445c515db09640ab069cc1452547)
(k 8 12 0xb536c0c3fa095ce612388b63c4f30834b917128a85a308a613162965d5c254b8a612e67287ff58cc92e8b530ffeb17307f95729854b53f6074e71e5a80d5c06d69c41d2d151fce284b92c5b6c30a5cfe1282048bb0693c2554992511e3dcc0e9ccb4e23084a514f6513d32930956d1c56744c9c45b167304fb2d571764f650afaa8e2d153f03091f04962c094114c8f12bf90e2292b0ab839251642d0d12c784a5509738d)))
(br 73
(k 8 13 0x8f15aeec2628fd1a1228a384acf04a1e054953c5b92ac9ff4db30db6a23cc78ee30a892a28655927842b1010c28f017147c8512ca34db01091cc65776108459ad8f09783014788b1b5147e727d8fe01c48473082756741945664fe14ec4ca47c151930c3aa47b3b04410300424df638486830ffd43eb678061944b380802250f0061e238d95a3324506330344884834701e70362e2395842489fe44348cca0c041fe41799418086c969c3c8a85679db0a2032e309e63cd508d440d93ec7f57cab5dc87431945b5)
(br 81
(k 8 12 0x2451e47cb816ce868a922150b63d849d0c8191147bf8125512a3e5c8f73126bb9d1537f9b64b98412228f25c1becca22c27e4b984e633aa539346611714336a864b85408854a65ac23f91e4f9706fb1288b080d09308422d32a78ace92e13c8a22536102f90f1953c54fc33869b2934f195102583394792e2547865254787b0832498df6724ec788f9d610d01517c82b269e8f0329e18d9dd61a618951585440d0c8a2c29a23c344a26a3c64210234e1a4561b577)
(br 137
(k 7 11 0x19de54a0a9cc0e3c57558cf2e15090248f04b38038f04bf9228f23c4a6541611848f2160801672784cb841168089ed9498c3773a2b5208854e603f53a1a1f36ce6f6469763267aa0410ad3a2b091a19008e4c7618df6c2ce0ab65263f629b293014f510046167278e221a70ce2161bb19443020722a2f9ad77)
(br 113
(k 7 14 0xc31e23a880fd0b24f14d1c5664d589094038201202b24fad17c83c8786e3c20896670d9e5370ce64ba3e0c0447bb83c824a3ac043fe8c23fb0f0546c308fed3d449f614e8a678d09432360ca780937f90cf64890d86734d11c9e6783010120200a7a8ec806489e4860c8c14d0fc890e6ca93b86cf3860250dcc790cc1808611590cf283c7398f3871e10cee821f25bb)
(br 57
(k 8 12 0x6185451ece018a26da580d9c344708f8a123623d6c48a3d6c9b09c305319a184b9851b52d40f6c048700887914ba38434b11c6c0212004240c4721d9c071eb22ca34013053c252b2d8e6970aac8be4094ff2e50a9cc04e539c68e6159dd900417117220214404956c25094a203b65fb142123bb9b625012bb5a70e51e4f05ed4252b1fc250113a5377611443961a1c34f225328aad80a99c34f2258f19c02064f12e1a01bc89a0519b5db45)
(k 7 10 0x11e47cb83225328a8791503fb50d23de65c8f61a923c1947b088f30808665c9d0c8aea89e8f23d832e12b082532ad9b3b6196658326329f8aa8883390fd1b1e468ac7e936108d0ca5cc8fd26069e433b76a308ce328dbb43))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch111 : ClosedState 0 238 (0x200080c000080200000000000000000000, 0x5df210002002020000000000000000000) :=
(br 67
(br 65
(k 7 13 0x2a030c2ee2f1862c12e9b1b45a44b53c12a284d8455441505424290b4553c22a7aec019c455234ec2aa0186412913085a2ab600d9497f4068a5a7101ff1b278074e01a28320313ad8f)
(br 135
(k 7 14 0x2e732e9109a52972192c649710d2c2409224640c450781206c2220e5120983d84449404a44c4c2b612e43a71b01145d397f42fb0f0062fb36d165fd45024298b1351064060f5d8193097f51400c7f74e018d8680645138f)
(br 142
(k 8 12 0x1b237d822be361ffc3c152681876cb8be2a3604d7c3c2425c52361a5380c3fb138f25c17d914262a0becb70d098155bb7e48b1347c93ec0a88b248b48e181fd8bec8b562f9325865301a225317f822c32997f764ab0694c108a89a225fd04b1b1508a372e3fb09d3fbd4549a237e13446442304c0bec6c9f22a06be9e0c5115880d554e9e75bdd360a68b9b31aa8347f68a0898c1a0ab882aa62983fb2ffc58991691006be37da983fb710f61)
(k 7 11 0x6d899090df655af9c956716111045aa569c4ee3c308961b09112d86fb38c7878299d2452e9e4b84875a580c9748d38896c17d9dc76aac23694cad0a46ca64f90a430889cca6773b1e1a24429390492c06222441262615b024f25d8c9642cd392e291b0d8f4d))))
(br 57
(br 132
(k 7 11 0x13e4a216426529a33114228d868e6169481aee2631463293b89a3e49f6398be40f935dc31dde1a91c3399485339e3ceec98a14cec3a739d1163a7319164195b7704c8b0b4bfa3ffa282632168194d981ff0684b0da700c560186a294e01a28d97e77628568b2913b5)
(k 8 12 0x65230b0461291545872610abb81dca6a2c20c848aa2c7430bb80d7317c830bba88e73a1f5f0035870c54a4617739ec81b80c5774244a4e4133245a79160c85a522a14a44ab1545bbb0d9aa82d3145851c50c9673a2a01ac22a0d4e62c27988a21762b0c8bbad809f25a521fd85dd442d14522371c891c761774d31d123e1685f21c98412bf3a2452e1a1892ebf9e10d84561706b392e2880c6514eb3719c8604cb8d84a0913b511))
(br 92
(k 8 13 0x2451e9702455610a65ff0dda956614b8f9342d0b404894dfd22d7f4fda8e28364d14c376a40956a61bc4a0d84f4875fc3f98554b5440e65d563630aa8f8c9de63cc986731fffde2ae3ef813e45fef515a9377dfc26e396948fe8912f0272539548129da9aaef3fa887d8427c8fe27ca8ad43f1e459cc5a23ca38efe8155a6bb85f29e3b7c5304e04bfe05abeaff24c5ff8125ce61505b8efe2f955d384f5f0be934fd95f302df204c77f17c84f930a951151458472095fab5507f13ec265c27d8a927be32812bf56363b851651457c36fe32b5412a62ff9d)
(br 82
(k 7 10 0x613f91f2e598a82ff23cc2975523c36598bfcb3551fcd591e29acc56748f23d848f9714dfc069470c8b38bd4552db31522429a66cc5fe1bacc615155ab192cc973f9662a2f90552e61478bfc069455430a8a3c5ff56ee0c93c3bcb865844f309286e0b6cd569e0a86585440b6cc540c2d8f29)
(br 102
(k 7 9 0x1688b0adc88c6d85544558f2dc505bb629995122d1511ce8ab8f4882a2bfd446118694b31e5a48c48511512a4595dc458a2b315b93d5124623c8b611ff884ab0bfe25dcb30d8a2b3552d19)
(k 8 13 0x2a13c6c24c20b4bd165891a7ec1970454473a0c265c94b8365a2a1c9862c03db2904f30948aa2c30f4ae45a090d9789e46320fe9e2a4c9c92e8b4d116421b84c6585dcdb122974f13c24914bb0e2889159d00351194942cd15865c55b6279842d039129051154f1ca24912299585dc4d99c12390540a241699a0c675161195503652154a40c9d629ddc429095dc84778922ca63884c2fb2ff8067912a0c5313068bfc8306aa8e6771ddc45a891b198f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch121 : ClosedState 0 238 (0x200080c000080000000000000000000000, 0x5df210002002220000000000000000000) :=
(br 73
(br 132
(k 8 13 0x8ceaa2d95514331bedb2931330c5ab55dd6c6abb9cc5e533f11401e73dc4c3fa8e127b3860c95427dad4056c0d93edaa2ff09453e2ac91417e28aa52062284fb131987064e709a391427d8f7aa0cda8546ca67e5a3f84fb1f978733be18ff65c4d516ed40cea817fec8a8f2250cda8d96a3f122994a733b94f94d9c314cfc841b098f6b238936671c5162d8fdec7f62636f393ec1bfdcc7364bd94ce96d96c4fb15454122ff1cc2953c7d90568a158da03ce33a9f1c22b1496f65313b5ad)
(br 102
(br 148
(k 7 11 0x6c1b56bd899860b412a2a611bdec8611bbb9042ac55aa377751354122d7b9309e47450b46127d91c4c8b3b879f52f0bdb25a6f660dedcc2238dc031bdb8d8369e0193cc57c08c0f3c1591a28dc6313fccecf010468a371bb5)
(k 7 12 0x31c89eca042eea2116268332a88a8282104d1c23c6a080647155115aee275ec1331a0ddc54e477656f16aee20b282d2f119dd4494168632d370025a06a23900a6f3765db0a645f2a75446f45dc93a8d13c0504552796a8e892302f6a619089e029bcdd94170c5bcb5c54777913144f0105ea22300504b926968835a06651084620d44bc01414709))
(br 107
(k 7 14 0x4fb0a84a970325e4fb0ab082f194885e89db2ccbe2a0632815513284fb91e71b636d45225ab1014de25650c97d984d964365e891937d94e17a64db48c487922152276c3236be6e1225e0c895231246228641697818f22500406639b8cc4ed82d0c97a655a1c86e3291894b0640a064bc952e449195da91a2880b142f134b55a06650bec43dc0806b12f1909)
(k 8 11 0x120b64c3b60848a94b16018276c7f3252e8b997702a39810e6649911c9e9fb09eaf92648e4f4fd80a37048c23e0a45b62c7048cc18b0b5162d466c4425e13ca45e1953cc20bff268eee7b3d48c546c97ca6c12317849f852770c867334084203a761094c19748a79327f608849389145b6911851283b26e0049fda109b9324f3307c47021218412cff06e040c8d9640109ed122097b1956221514f02b224892e511561054e69cfc3704829949dd443e7b04ba9e3b093a8d0941d9036720925d22094f5fad55))))
(br 69
(br 137
(br 159
(k 7 10 0x1589a95983085e24541d6c90ce810cb8682af6118bc2aa27e08412623dd3612c210cb9664ba77659f1433ea8ce15633542aca6494cf60897ed5642ee02febb59c34f601a8ecaecf79301)
(br 150
(k 7 11 0x29c3fbcf06f903048c62b76678cb7662044195314d8d160abd8986fb738080cd984832651511fec55bafc0c4377362ecdf3a5d8574b23efc0c656f8d0df6104a207b20210ac45703c507f6b31ec3e1dbb0c6a27bd9193548f4b92e6fd211aa2259b66b58c514387476831c8c9766f657767)
(k 7 11 0x5d977360c8d8bb9b011760203474110cec87c6e5ce76cb3c260c80ccb76620ac116f9d1bc51038d022de2b0340f14178be40a8ed9907760682b07b2321bec1da0834a3b202ce3c8670d2ec94c7122ec94670d1104c360577cdf7643a0c6f41d98de0ac1ec97e8741ddb38c87b06b3908135da9cc4019b0d80d8d6280441ecaec659c0e3c033b2771b151dc13196739)))
(br 145
(k 7 10 0x215b12e288ace9dc442e4556c106192fe8f8a8881202674ee19151d1b1320a80f6c122205665b606c54247409872362a315bad1842a0a8e81d9d10661971cda9343948bd8889ed5046d443090bc460621074ee098848e037b15513f)
(br 57
(k 8 11 0x338b69e2d8d81a0fc345f215d2e7f97298e2d868aec88e03b301a019911e254b88a2cac250180603b76b4e00cc46f1580c5147c6b38b643da856678f0487e061a1585c8e0eb64246c533d82a3fc8125fdd9122970ee3cac123180f6ed4079c2d8895d166d95d164fd9882f91deccb3d936c136bca23cacb6089ec3e1d097f0ee5fb0a3b608a5da8ee2d832123b664c8130604424741b06872097b19d91513)
(k 8 12 0xb61d088bfe064a2b61eedc51531441572848f888f6a50a22f9144df647826d54c74040c8a812475a808d8a5511922af67e0091d11f564a941f8abd817ecfee51d090ca9c390e3f00c51b504562030c93ec042ff8b61d24c122219010661c7ec214e3c4204a3c0c3f5d8c994c41117fc308190e8f84888083928888646c02474451219871445e0cc4851f53a437863a64a65eaf67e2a5fd09eb62d916151d1316cb11da70640cc7e1819155b22d2e04c6454746c150ac326218b386c1d1dc5c472b30f396247a711d62191387b3))))
(br 93
(br 57
(k 7 14 0xb58f6d164390ced836370982dc54ef38485a0520766b20a6cc032ddb036e70b44ecc263cb97385f20e4c28a653151a290300c018d99ce41237308cd9aab99b68f2ac48b58f2a8f82cc796612e603203b35539c1901d9848a828864076aa6b3db1d)
(k 8 12 0x11e14b1e15df006ac74ab8703a3e2600c91b6e26ae1c1180cc4d5ed854bfa3a6e6182fee18be41d4484f57e97261c497f4e767f8be41b0259cdf61cb12afd0743eb95280fb6d99e24bfa67fddd58024533836671fd8ca47c4f38730f87464ca00d846f1377beaa178122d15465cd4a0640e4662d55cd4b860a54c5e0ffe970923d2e2984968451bd589d55cc8d8391ffa98cb98ae5317995ea478b225972da58736d1e2f01b0947168a8fe2f23c5e1599191db3))
(br 65
(k 7 12 0xee3f13c03094129fda277647248a7d385267bb3645e7e05473091b0e6773930b3809736c982ee9f5aaa3fa64035297927b24c82577d9064bf0c0aec8065e7e27809730addd9eb63c01bf8bd824c8a8e8872d8fc9716ce45b61094c31e8a1491e7e065a1865ec42b8258c364b8254d940f9ccef0e7f07ea61f86f0f8e5e478747fb2326fb)
(br 61
(k 8 12 0xb533809ff45b1fa1c3c98433131f760647e060d84af85167006b2011841251673fe8616701826ed5428808225b1b0a336288d99d54dc0493e482025cd133a0076534d91f15a094106c56ecb38687d5406b0934747f0c24d8480812151bd95113602338fe360f03c5f20fdcd4a4fb1fd8021f87f38ad6705141a3cd812a5eb0f2824d4182fb0d670107f860fc35cd4a37b20346c1d0f938f71)
(k 8 14 0x25117d76ab863f8bcee2a92603122227694a62683426b3834041dd9d053aaa51c308f4c9fc64ee30a3c1202820c4c2264f02405447f264053447642ecefd9913203b2220094bcd92ece03b3863e2695475868ee1f1e0c21513044ee230a80eca89f91e2faa89a3a47bba24996d264048daf8f8e6049d61b8f0d23c3a9a3691eeea20a8251ef67e10854561ec9d738f06c992780a34442413444ff227d8a27b1523c12e67e0081539848d873014f01b3a7b024c2821f6755d9ad))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch137 : ClosedState 0 238 (0x200080c000010000000000000000000000, 0x5df210002082000000000000000000000) :=
(br 81
(br 67
(br 102
(k 6 8 0x12191024f39026121284d3d4454129c8243c8942f132227a6c2fc093c9426a3464885f0501822194f5131)
(k 8 12 0x63224c82e434f9704a884d091c83e4a016d458a185432722865c19152c68c241509f651a2d087209b1054653d462c0e4124f01a8a184d0304988720c944265cec0b54272aa287049a2c5420b4605684327224433ba4d03065624fd082adb5092206be9ea25202ea20b82fd97c745f9d514f1528c329a488189eb52f9cc1bd444b174607ff0207034368b9944cb9de4d244322504bd6b161cbcc948be4f1ec5f9d992760454e4b13981585c6ec50346312040e16a831bb199971323af50e45f519d150911))
(br 102
(k 6 9 0x8822ce31090d4e612d18222d15390446a12d18c47116844554451806176718b8946311102f563189910aa9a1f1864e5517c8b5ab6c9a8f6e613d445405f2354dd93119)
(k 8 13 0x14217c87c50a24ceac2913f34450d80c9e27e6942b167ab36a88972c425444cd592942662864450cb80722a2265b2aba125290702513ccea357164e4b815cd2c6ac7f22c6af453a09aa2331dd58c8e82e8920c2e1522f905f3b29ea22a0a546a29a1ea2aa202e2deb618ac8818be1b274ee19672adb34625894ab1b97398329d1514e552fd95626745bfb236079b57ccd18f33b23e527213f78a6c85f2409377c3e3206e8c1b2acb8c42ba23681bb1ab9d0911)))
(br 93
(br 73
(k 7 11 0xd928364fa4d3d440204aa8a10ca8804aace27c1e4e0fd0aa0193cd03a07012a8aa252d4049e341c82522b51b0254ce90d80fd53191d33217f98a8d0cd78124f8183f4b4b51c824b51340c723953427a4091ca9d08321b8987)
(k 8 13 0xe8905444e417cabd568e008545231558183933d5a340be51e1c1cd5a344b866d61f45145290ecd07d1046042fe85f3420722a2204808f899424691a2a43b389f19dffb0e8d50808be446b3404cd1bdf0443627334047c0cba5828d17cabc468be685bf0f910f560330e43a8b049c3e2a2910e07e90f564e1f01d1372ac11af0640fd55c09eecd3340fd55cfd08a187142030cb3d58131a2f90ae4d449b85a1150848ce73be27d779a2ec0634df40aec4fb113562f9671f55))
(br 77
(br 79
(k 7 11 0x24400a341c912f412b8990146a2c12a882a724084ad846b3fcdcaaa3572d00407e9341d328106ea21b92c586e552452e022557a108d0083f41d32814580f05c4b6b222884adb890226a08394509f6b5355b2b84300a682aae6e32129ccdd26d789a0e518dca30928ce66413ecfd9a8d8111)
(br 95
(k 7 11 0x94dc278dd45821f8d8a8a2d101facd4680fd0f3711b8625550109ea2252acb847513693a1471c2d25d1d901ca5e2422364a0d0471b25513fa30354fec48f82a2b508eb157c8b59a8d0735)
(br 83
(k 7 12 0x970e406ab11c041123cb82393d4432020955c27d8e0cba2e892e024052f86024052e4ae20e556866f89b2c83c9f7a2026e00da0e1a38449f60943ed457d921c9a07da8afb3be4394d8216846d4fe8c1bad44fb1b298bd16025c4b5472d4656c8b00fd51b1c135)
(k 8 12 0x4471509f2cd89c9821b2ca3cb8154ba389715c66d415162aec19747d14501b2e0bc89444f86aec2ba267c05e4488956c4757e90acb10d53089b56cef8b1d9d102d27dad9f8d817ca39a342890ac2e0ae640143090342e0191b1c1a327d422db06ad5e0667cb3b258827de0d080ec1ab3ac362441346159f05567674457105e4a250c886423ad946afd224404e604a468d4c8923ac7045f26e0c95e365306e32066bcb491895b35))))
(br 73
(br 107
(k 7 11 0x9a051c8993b09014dcaf2441c1548864193b14ec8184d0315653d93900d046a848bd3204a5c1cec3909ac6121b8cad96922072643272028ab1b9909b1244129957d0803910371f915b89)
(br 79
(k 6 9 0x4c9544cb8a851226a2464745146954026d92e0971012025a7629072441b00848030948fa91a5a48c480e46fb2ceaa1b1b5b2b501195b)
(br 83
(k 7 12 0x92652e0948e08b12f2c48f827e2640fdc11d047389274e0250d2e373e771ea2d38c9ac4fd440e46d2f3e772c4fc943b1228e0304c984a9713c26c4041c254882551488a212e212824312d406451c1b1f809d91349f6b501195b)
(k 7 11 0xab57873320089f560191e370544027547a8d8a9ea092c5ea532f9ccc87accd887acc97fd1f0544fc9914705123a11d4481550089129145df641dc6c9427fba8852775500a035148962120356006475117f81202558d012aa44aac4c9ca5fd46ed5e097c94b105feab2d04a09f5991c4bf021abeaab0bfc6cbe5347513f07))))
(br 69
(br 79
(k 7 11 0x1474271512d8250697ce4441503e8c0c0c8e946b64b8be723884c24a36d17f34d1d9111b00901ebe72222a73039115f0a212e32e0360f173ac1e1b25024a2b623467e14211091328409288fc096d6c88d180867090e5cccd9755)
(k 7 11 0x1c43fa30e2519c46cbe7e0fd7c3fa3235560d97cfdc41d44171442e0e0b8a89751838485107030be2a970fe8ce444390083f0727cbaa9622f888e218af9567311cc52f4e5ff12ebe710234671df0e20488d184183c1a12232fa2360468c0488822b1072de880825c6c448f4625c6c5fb7103b512da39c44b848e69739115f3f6d))
(k 7 12 0x121d264ae8901c03f48e0ea38e7e12fb207f725c6c4b839f84d04dd84fb12f3fb28e488253c05b41f86ed401090fe8c46da80e5ff19a0e9f336ec5b024476404aa6c9fe38f8438363f095f2a8dc1fb668c288a30f253f1446ed4518041db212e23e1b8ae0fe8ce60480adb8b68a20392802514736401070993df))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch154 : ClosedState 0 238 (0x200080c000400000000000000000000000, 0x5df210002092000000000000000000000) :=
(br 81
(br 132
(br 67
(k 7 12 0x8b39807e5ddd1633ea2c8345e00c9e320186e188b1d4b83d84131892e322503c349707b0a28880f6101ac2c6308c85fb59818b3b71865fd55acfa40f6181ec25fb00c1a09bc8946d14b4ef458b2e60e80d1126d165ce64e96b08b31d1ffc4cab35ad01866ed73cc451186cd3c3c864c3360c987deec03fb8986301929e403610fa118426285565a0739f486a13ad21)
(k 8 14 0x7cdf17fabc443084c2fb2ffd08032d508363227685a2034bfe068def888610df2265ad11649f0d86ef8f6b535ad6d0b5422a96a0d1b6887c442afb83f91f154592a9bed6a6b5b561de3a321577c0d01864bfe688e93a35072d5095e778e8326100d327f5786f495e5a289ec9a07d12d4672a8ce361bbe4b81c7c44252786f94f869222280c377c251f0232e7316b081f0718c1a5a26018643ff87d14d6b76417fcb5be16b7c74034bfe552d129cf0c03c9f278e6184f449303c1a2ffdf2acd41c550989e0d2ff81bbe13edb2b535ad21))
(br 142
(br 67
(k 7 13 0x15a685e0a0262a2f0262b324d05a3132ee15f2f32220275f3316096a425a715391b7ba1681d340c2501516250178c0d6f48f884fb0b6cc3c156d82b222e0a89f69f05fdc3d900a8a20c559563672e00e44de20c565c4186c262a0abe9e0797c17e76665c668365d22ee0c979aaef01f5e35998b12e31451232e9e0b89825a90f04442035f1561)
(k 8 15 0x85b21865c1901ed825391b80c48afcb44a974f25d841697c846f96ec8421e0a2a0dad92ff969782a065873461ab8bc3007b68b03e325e6c86f12ec9b9423568a7837897647f6af01b08a8e817ef1c2ff7f578999da11869957bbc747a8aabdde5bb205bb24b97dfd3c02bf8195e37a5d3d3272364742e27cb97c1ec2029bd37444d2649a4b80f975f617f00dad2ab0937677c9955b35b23e22274144306d560b16279344f10c4a2b99399700c05dd0e46f324e86538d59a8f7a29e2a13c5479052746a9a0b97c5a35039107))
(br 137
(k 7 13 0xdb4b9bec6126ef9763e48832253930fb8de045865c032841ca111911846734268c82a619718e0ed11ac89089e1b0dc3261670e49761f731c794ba44324bb0b3cf8224ba441f444ba441cd4051860c610d26ef82248838fec9224594e3b82c8825a71539054ca056cc0e0d26cb82a9d1ac8a7816d99ec5432054ef661f268365c8b129660d2d91613f)
(k 8 13 0x5ac23ced864268c84dc332c881715c889e431585e5c3227935bc0d0b916b226cfdb26d1905390724d1907f92269680f26e383c881888d92ff8c27e03ce41eb2f327ec33a01f2ec20fc3c17ad097993f1b39b51327207b08f9821069f2e2a2f04f0683c5415112d5de5d847491038886a454a9113908611539ccb8060591dd021159700e442f489fa7850cba78f26e48829561a9f94211d939990725))))
(br 93
(br 137
(k 7 12 0xa91e0e3a1b91e064783b982d10dd85e309771ee630a3c743fb5e5d9573e03bd89fab66b98cae901decab66b987f684612bc0d55a340e3c0feaacbc4d30a3c777c23cb4bc1b97d0abd1acd055b68f038b315038e837a105fe07b32f0651ee61fd3040e064740f664399cdf7561cc9f6426a2ed9c30a3e7d771acd1f)
(br 82
(k 7 11 0xa88e3781837bf81b28036f51db36c94590b42a16a6ed8c89e5d966b22b472ec5659619712ea6070d56639cd407b357cac88e39d695ab32ddb0b46d0aead1c3221990262515a3884df599680d18b78a96f5118d84ef038188a4a2bada58f)
(k 7 12 0x36e944c86e0b40d4f6db40df6e85661456a3c8940f6cd4bc59006f20b8cedb9839156d88e3930cbd2c393215a3e4a4ba8d2838990714c53e5132a7a20b795876625d4eb5b4db09accbcb31bf5ab21e6b76dccb356b4401e896a030c28bbe0987f6b5b40941a1fdb337eb5ce942b2c81c13ed5e072ac8565b6e603bd9a94252965368dad1f8f)))
(br 73
(br 132
(k 7 11 0x2c968b2322c81c7e52aaca63a1cf5643a9ac8a6aae64208432561086564993fe19323a5a89f613edfcfc3f93ec2453564564215dad6b68fe3f3d847af1081c764c2a874bca6038aa8b5a6d95a5655a12b45655191f)
(k 7 12 0x24d2215459ec5e6db042d7797b69f812cb9ee4c1c6de080cda89a07b6a509433323e0c84a2c80cb908979925f0423cb83c98e83a071449a00c1281664d9ad611d410390819372bd33866ca66b49748838faa80605195841cd280aaa59150269b97aa96456321c829b9aa80fb591dcad865c094bc0e56590065eab2232ad432979b8fe3ca444a5e4d03db87))
(br 65
(k 7 10 0xbb7ba7cdb2c87745be09aec36591cc5e1da33f05e7e550652f252883a3c0701a3c764c3fa64745325cac3dc061fddb12e9157179fd1c3856592845bcac30eab43cea85a5e7f1eda6d8642f054c3324a569322f3f5114472194b84a3c8976c6106de40391bb00cae8e1c194ba6c574bec88b392bc5ec2e2aa1795cd919115b2a3ad02b0fa3a18f1f)
(k 7 10 0x8f1d179f85587d9051013716a0201ac94a2b6da297c6f5ada2ecbfa01af954553710f3a6dad1f144aa065ec151865c745e63b99f83a3d8745e7f26136bd32134fc2599df09a613fad12f5a3a134fe30cc9fa8b687e00894ab32518aa25bb0705112da9f8c2abbe2f8ab778e2a97c1352822252bb5ad1f71)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch167 : ClosedState 0 238 (0x200080c400000000000000000000000000, 0x5df210002492000000000000000000000) :=
(br 81
(k 8 13 0x42609faa8e6771dc1c5e4a0533fc18b245dc27038a61282704767e5ea26f86c14587143fb0bb89739204242504b0ce8c3a24087f514eb0efb680e04ce89e7b03ad40930ce8aa30826759c5f2026746ea7414120fbf5605ac2ee12e611897fd44f607d1d90970d4f1c8970f0909d97c106322194b8284f87cb9c8a23b0c4e75e12cc674266421a8c0342f6a372e722768c0f0682b06da8dcb84c080fed55149e1ffc2e2612a5c121e13e41e1a0684c2b4894c3ed42d1b425ec19128ca5d83f565c4b099d613f11)
(br 77
(k 8 13 0x18e1ba8c5f2049a9be356d2f01c9101c25ec63d195412804dd47be2a9f8b2090130e5187c80987129449f66a5e421284a1fc8c390ee6004b4ee4b80744090dc94091b80ef9667edaae12835250fe2cae28814ae2577910d4999d264ae730c30e51533f971cd2243cc86a5e1382345646f9be38d137091c4fc440901e5c910c9821203cbe18370106f82a38e0133a0711650047708b08860113c732e3b84482c28a44aa81143309be8d07809b8ee07352593)
(k 8 12 0x244ff06cc412b8460404a09a82881f040c8656709870396a073f2f350749104bdc09091a04747647edf12e3b6628ce4af5ab09ee044580207971d35930fc254b8fecc007441c3a048008384e8813be2210cb5975702425048fe0797470ff5ac2227ee22be4079312fa34e0e812223604426b4026cc3fadf68c39a2ad01036651100e23a213e0f2fd92e3622e202444af5a7f021825e7e048e8192f0323f2f09870824a005647e9397083a29d1f85e41010907356d)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch170 : ClosedState 0 238 (0x200080c010000000000000000000000000, 0x5df210402492000000000000000000000) :=
(br 93
(br 137
(br 139
(k 7 10 0x2ac9c73a10ad6189185023a184cf66bb730fe80e3087f03811d00c5361890cac28f0481a53037306ec201184a109672717c86761194dc1205f35a066a006026118412ce2f9012ce3786e3fe99c0d867c47808de6761bb1f)
(k 8 12 0x976105c25cc668dcd42f9270c2ce21890125db0b38f81209c0e6c61cd244056100c259c33818611f398892e01b099e253f73e1e5061709478a6cd55b080537478ce2161890cac28f2942474cd03f55603f5566a17c93ce8c2318491231a444ee75d81cd8066104aed9c4f30e68f7bb09dce933526cce2f921010257622dcd863194c7437279b08a37352118734052b8240625e243e0be49c7f4b812c63ac20743fa1fbb6719))
(br 157
(k 8 12 0x212380db4c312b6c9c031f012ab66884b509f64fdaef87db79eb4ad3dccf566fbdcce2977c3f5a6da4dee30cde8b68479445f24e5d8fc6a2851071cc6defb45b4091f110a551df0f8e83c8270c4a55ede88123e078632bbff6345f24e6e03f42f9508b5ad09f6b5d16d14403038746d4688848b58d07c78f8988d10c781ce7085562f92aed421931d0f2962d496949f73ac9ee0f338ddce129303d56cddb2735)
(br 132
(k 7 12 0x2a27cb97613611064a03309121f25c62dba37e598130900d64575a55884d4b30424e6a10d6a7ec0f09c84a530b6e8cf842ab085563a890849c5981259ad9730b6ce9566d1a9328a36898c861a71388a13ad8d)
(k 8 12 0x2a7f09026133e8d02182825ff6c644cb08261225c14171b84c246c910c8d14689848188821345b6fc914bcf8131a18624449f12f122f19468e89e0f01ebb6111c91039f46d383210cfa35146d27c8431aa4f37e9f0f0c6a9618d3727250855630b687c4f1b93861018169c47018d86d0952d688e035682f9b30421e4f239a9568a1a854c26737279f07c7f0a984334cf66fe123a1a9146737271915a3e49a9409d6848e84561278d51))))
(br 77
(br 79
(k 7 12 0x5098f5a0199432da1851e4681d695e5a049cdc499a12bcfe04cc8cbd8993d71c7928985140146819698f4216b1ec22c8064b2219b76028d7900425c40ab08246e7718635944cd98d4b52acdb76e2598ab67c71aaa833a88295c1d61234da9a6e325e136bc46fa9d3ba0e55b351a619911)
(br 83
(k 8 15 0x2055627db892e61b3004c26e558518f0dc2461b89146e4fb00c6eb504d580879289b809d9015a804ec9be46c9e3c8940109f714401090fa317642b5039761b7ba7c1e132e4c93ac316db90ec3ad298f74fdd93e6e12a783d9587444bb94bfab325c02e21fe5cb5a2889457e5226acdc013b93bb2b304a1f6b47be3b994a6ad0f2095deb4a665219904fb47329ea9d2fe86eb507e9dc1cb721c4a36652f35)
(br 95
(k 6 9 0x6e96bd47af4adc5f22a801210c9bef8ef228be41b8a9877d946ca351c351906a4a424bc49120325c4ac20c84b28e86cd183fe8ec9be387fb76ca3494616511)
(br 92
(k 6 11 0xb6c7b70335e4b82677a49d6514603512844b228f32a5cad3292e7f530918efee95694ccac3a2508df665005764e94cca13d61fc94696266844ed18df1c4a6561df)
(k 8 12 0x242adcba4842d8327755b70ffeef00432e5c757f49940051dc42528994dc0161a0c4a65a3df1e427ee7c9f13ed6a02771fc66dc770cb29a8e9166dc36653731e8c790c83a2cfaa96dca3e92cd462c8254a6eca2f91e419b722432361b98412ca6b0e5e4cabd3ab72bc519863e77a48f04912e9a11bef4455abcdcafa3147d216a96b45f22b4548f3086e133ba22bc6c05f2b6a5372c8b23709ad35877b)))))
(br 73
(br 95
(k 6 11 0x3ca99aaeeb601b471e40e7d3f69d23ddc713351cee1080c9b0da3a7ec041c0c8276d1ef60c8fe07511865c0d8051c7f190900432b70646e3c890491a7707651d)
(br 83
(k 8 14 0xb082664740ae5e64066075421990903277c752a64be1c018661ca5b72647c360acb2ee7bad8f11e3cb6c0e7c5fd265b608e3612db2fee883c90994796d819b68f3e9fb0951f3a4c96433f58cd9794b84b6c048f770700dab47f20da7ee7d3a04a440473298bc658db63449fb9f0096a32f22394aa291095941d0b8cbb922190291e23c33abdede2393b5a05f553a5319097b5b)
(k 7 12 0x2a8ab0bf569fb879f2854aee1e61c648f289e4552da96dc04840041c0c95c3e38f5870ecc91a018dc6709870e8c78d07552ac1fc866cd6c7cbc0c826b40c84819091d2a9baf53ca963c730ace219090051a192d5b1f7b)))
(br 69
(br 79
(k 7 12 0x4be8b6b64618d3645f6d04636b4066eecc0cb0806110c848993e07e88c20d77a387147b6144f225a347ad9468f9907f21d94f4424132f8c8d86116e3ca108864244cd936d685ab6812a62289a3010010900576c30e1133603b22ec04bb618d006790cc787ff6394c761215aecde8704c19bb0fe8ee19d9616755)
(br 83
(k 8 11 0x72d68e59f2ff90eaddf05f09cf93f4e5ff0133e369fb0234651c39cb5a07809a31b28eb77c973097fe745f0992e36872aeb4647113d7c3113023469717cca2fff2d3861518994ea30f8728c9f0693e264fe5ad122250481109bf1e41d8b9bc241a1ffa32d40e26526c31109971bd1143caad01fa00c8f76b5a3df3943191c633c81f288e1890a7ee9c049848e23c13ee07ca11fdc9f626448091156b19360647a3d101)
(k 7 11 0x64ee11dee7411df0a19d7bd128c010059d54531317c8aa688feb63f817cb0cbaa8aae627a3cc22763c9d6155771107f0fe85f2aa3f8536197991d024221d0ad130084a88011304c9d01ad8f2b42604a8a456c614880315398c4c20be4063d55ec841b0083c1900d5b651a2ac5f2f61fddc4b9840255a35545f312d91193)))
(br 65
(k 6 9 0x478ef467b1852eab3668c764c8f28d6d4e0ea3cb65ff01d1e1d06577a35b1b13a1fdad0f548bbd1c3b694e478d80304832c25eaa23deeb46d0261cdf6439b2024be1e7c5b77a31f)
(br 61
(k 7 10 0xbc076400764764c558363099c1203b2222a804bc7c27d1cbfe27d7c9f0d2cd683a5b1ce3c6c2393ed3e528e6b63384ec88f2602da03d0e3e0a2026e23e5c0d732d4ce04f38a26e035ada6fb)
(k 8 11 0x2347437a2074bfed1a10111327d6847984e6097bad17c801111bc12f60f3cb1e3f888c961034af6f8f3280161971d93d1d91462fffb809a3045860704cb8d87becd189fd94726c2504fb8121f760227424b6094a58f9d146b68f770fe8a31327dee9e51a5c6c6cfb89f3e03a35ada0246100c7bd80e094c888615519b76d901067d9552240e0259f6404471c018571e4cb091a12220241361510018d17c8576ad98f7bad1f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch189 : ClosedState 0 238 (0x200080c000000000000000000000000000, 0x5df210412492000000000000000000000) :=
(br 93
(br 79
(k 6 9 0x455a04ac2228f0612d4c88a7ef145719a2a973088e88aa18515131e2647a55394787a5561119d29c0952d689c09558d)
(br 73
(k 7 14 0x87128a8271e128ce9d5504c04b9922092f378747df82c8d8944f5533d581fa30e691e42184122636c1206b23c894129128513b66e01a246e1e7c252a89944b99220d8497c390e218fc507582890a81cdb4b8251ee60125a898709c84bc04431286123b98bc25225391402138f8d)
(k 7 12 0x7912801ab3f9ce3c7f0398a8d009781b4732ab5cc24c144844e60be53a47827444b0107970ab02af5591a2b44c01cf91b76ab021fd013023d55932091693a9744b517ef7c00a35547a16ab49c5f214a8e2d9d0b744098db315003165bd54ca51150be4439970023a33a355424018493a569542f968cf8871a1a218ab739f4e8871ab25691401c6aa9426d13018fb9)))
(br 95
(k 7 13 0xbcaa006122116978f5131e28c0297811113a224e05a2a7a2f2a8fc711ec791ec76f8b54eb09e8ae8f27584614b93a4a553981110945a1cb053a221bb293bb87b3f1382d7b8f35006f2511296a5ae09121161970bc2406ecabdbe095c45a89b328d664e0865d467f559e8ee53358f1d)
(br 96
(k 6 9 0x1021c495b41b495dc9c31d3222264451f5a12a3cfc06b3a5c0188b0aac08372c9c9847350c783f46b9a5cc2aa368fc618d25271f)
(br 99
(k 8 13 0x14c3f078f7b07f022580c728f271123c7a5e15a7f1e4cb7da23f2700e15a5012251501a3112d684e3e642f8a9fc086f510bca21228cb89403e88a73a5694cfe3cf47425056253f8f11ef61c88c0839308de440d2c90ec32e159663c568de7cc1bb252702ff85f23f0d035649d618f0c2a20889e7409c783929ebb80241e3c7428cb82b128065c1f0451146442580cca00a997e1c3f00a8848b21f804eea209806d41d078f2f35)
(k 7 12 0x26404d2e66b49130894be7e1bb34a33f270c33a1573fa29d1844a7ea22b74430e6ce84a17309f8f9e82a8684a27f6c7e550d3904c135d99d55847e1c179840fe04bc241f84a0e06894c3022218412e25f1e3e0bc123441d320051c23721f1fc7c092e007b60e2f092842c802560907478f356d25c178e848c2220e8d4ab1f1c422ee034c2e2a13f8f3d3b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200080c000000000000000000000000000, 0x5df210000000000000000000000000000) :=
(br 97
(br 132
branch0
(br 144
branch15
(br 136
branch33
branch40)))
(br 85
(br 132
branch53
(br 107
branch65
(br 142
branch71
branch84)))
(br 91
(br 77
branch98
(br 81
branch111
branch121))
(br 88
branch137
(br 94
branch154
(br 106
branch167
(br 100
branch170
branch189)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch196 : ClosedState 0 238 (0x101002000c000080000000000000000000000, 0x1dfe10000000000000000000000000000) :=
(br 167
(br 92
(k 8 14 0x64418287f830b8cb887f1d4746614b93f83d7f0a664754c6a8b8748c753886ee298485e199033c26106fc2514ff81fefe3a4081be2985df7ba3a9c79c99471c447c352186645c07fc463285188b3811eba8753d71839d0524fcee80d5a808459f07cae8f937e103ddd3f8283283814c95cb406805c47686ad43fe0682e4b513714c468bb272409020f47c065073a7a1d8177dee84b6196a51613d1033a4fce470558112e56e459bfb54a7641bb67b2b613967b213f7023faa01fbb2277f2d3b)
(br 132
(k 7 12 0x75530cf0984eb28958ae067153ae63a82b9d62945c6947515864741fe08a568e148668b9d0e8674a1618a942b1d210518b5c90694410ae2e75c6a44903fe56410ac32ae2154c760c7120c643f60ad06321591c53190fe8e6532103ea673713b)
(br 102
(k 5 6 0x9d04f93b572048e219691842e516ed89da541)
(br 87
(k 7 13 0x41438190fe868198586d99361050e93026a238ed0ff80465548100f9eb0d01fd32867ac7d7c2e834526f8a623104d7d41fd1f19238413b2cdbe0f9aa9b281a166e0c472a6409183175c09d9c259a39983237017c3190fe8dd41f515c7f4145858835720e2c3b41473545041a64d56633a55708ce603f43e4c94c0de5b3a58b71)
(k 8 13 0x1b9c57e1c55d741ab513257714117c8a710667105005d4052988c2d3b37364572d39c302139532e34b16239c48cdd11dfd04330e4d47623004160e5c46fa2a6ae4ea2084f54a73304760ec648e3ff107d4572d08a66852127066289ba486eca2e8dd1c07f8662ebf05d75063386aa03d8b10ee81faa67f10a198b0b4e5470c9183d8b53ef16695850cc8664740f7d416a606f66169a8f82d530b4d49d5c9911c1ccc969983e6086635992d197307a32a537c4e6ea64f499352d2387)))))
(br 157
(br 79
(k 7 11 0x2ac1fdb6822053cb1de107ec646b71590dc6a1db1884459c888e143069d6561c8c607f8b8af3c667c5f2a8221d00b8ebfd607acb53390f596463bcf21ceb6b09cb4270e41fd93f26fe8cb5fa9a9025f1028a3fe9aa5596da1ac223fb758a203fb324ffbb7149)
(k 7 12 0x231d19d450e4a8f6d43d4122c8f57086723b112e54a824590471112fd93f4cf0341487288359c234383405519f5f1440c96c3e0902d12f9c41d4e9e8191dcb0e5212702dac22820f48a4e084f5963a085027a236a5282302307840fc81a32725b0e6290c633383e42ab3ba86e2b9f15415454c188e62c188e6044431210340bc5e78c86b31715d))
(br 137
(k 7 9 0xea315d4831d8cdd97e2e8c9b819cf1d6ec198b8ad14c4185d444288cdd484751bb28316f2e8ad159c470288a322288f9ede2b04431e28c84135651bd8a8e6f3e418ce4b007fa8b7cf9b8451f32882111703fe1dfb91e119f83050148a5d91584451714cc61147fd7687fc9e0c6431a0fdc8a1b9bac7ed9f2b49)
(br 142
(k 7 11 0x370568b6a18456ea32dd40515a2868865d37af88a2b14c7605653767056be10c147210958680a07d98cc503f4634b439ac34566f3e087d6e2371764dbdd1e0c1564228edf7eb711efda4199d7cc31acd514e41b7db0641ddfb9db3e6ca2958675f12fdc0b1aca5148711c9cc76b9f3749)
(br 132
(k 7 10 0xac41b78836f14cad14c4435f05662b5bb27cde22dd8eb451167cac34758681b760754c0296bc83f686b22ec1a0cde40ca7e60d154c1afdeec2b20c65147c029ea54e23dc15e4451c7de0c9f2295f688705032716b835f49)
(k 8 11 0x72221a0888d748152a0916164933a2c8d61b93a48f8839d20cec72ba114fc4527b50eacebb26d3edfb1b50a7527cdc9cc70e7845907fc8bb2d61a2296114bece0d515240d0ad7c4503299351f379f0660a21ba8ca6e228cac83ab3872199f0d08a5a0447e7cdc113288a32b20cc1445191ba4a58089967cdc32b7822650dc650d640503f6029c8330621a0c1b8f8283fd4c3d47c5a6e4e16a045f228dc7d8c810f81df5532b49f787))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch207 : ClosedState 0 238 (0x1102000c000080000000000000000000000, 0x10001dfe10000000000000000000000000000) :=
(br 149
(br 81
(k 8 13 0x1b311580a1b5d8c833388586d19c7e74423e4b215b7807f8fe5876f1f9096560da9ce5ffa1ff2bc638c8e43fe6d1874e3f71df9f016ce68f68fce73b43fe4e76c381cf687fc6c3c10ce443f68934e0b3e20c14493929cc59c390e43feaf1994e62362dd84ce1c8fd0fda1ebe07fda1e01e2ff17db382b3133d38e10ff854adc970d634e36ea079361b079d81e53989b407fc6d4e677107c8326d0adc41f3e54853b1e1158e4208ed62a5a903c361ff83051063fb1883d3617ec7193e53aa6ce1b7501)
(br 99
(k 6 10 0x58a775270fe04276949ccc44a977c3f815f0361f89e7c1c8d8787fc3f5f15e72311d8cd16cc07c48ec1baf113b65b8595002198ed28b39b3f71)
(br 135
(k 6 8 0x3ac08ccdf1b4623345d1056ea5386c3fe1f89c2ba70da2d983f1d3687f2c6d1894e018595)
(k 8 12 0x10e24d39d6a729ca7454938564e17596e8e1e7591c2ba79fd503c710ff9d4be539243663a14e33e65a55640ed124f2a5f0fd52cc1fcb3897ca70dcad7f68490feac475428ccb40dd2b890e4fd381fdbad14a5711baf11207fcb76c4180962de23bb43e6c07f8048349295da1e963867c709387dd81959a5785647fe4093e1fed174445b30ff6ed950645ab1cb0ea53a571d5e30eb0216e057c0b3a8d61b5f1ac6d57d3a2d990a5b84562eb962bcfc9d20ace95c40f228bfe2bd169c591b0b30a4e019567))))
(br 104
(br 164
(k 6 9 0x2c81d8511cbee22397ce67cef429c4472b124be720fb214e22ead466513101662472b17c9273da008942b5975)
(br 169
(k 6 8 0x1bfc9d588e66457a74447f1cb989daf1d3f1d472b6095d42531124b761710cc31712b092c25d128ce212b39a5)
(k 8 13 0x221d85061a507ed25c46129495d45162a0cc432eee0c0f5d87ec6429298250f0da0e94e420c042c9e62fc87ec6cbb07ee0c3c642a81f636c21c4b10e8c8d94a9d1ac740ff99ec4c5740d806a4675516e191b5903a33764a768af1e8e8ffc59470f5da670b11c1d317101e01a537cce3a4257c22887151492c8e207bab09623111c62e223804e574210bae62e842ed51a50eb89581fff19c6edd50aa3e16b99663b5e5995484b315e3a3e413d199b)))
(br 99
(k 8 12 0x2eafb393e14c534fcd3bacc4040097de4471fecac2b310f064195501eba2b4703cc4255f12a3d894287ae2023603d1c3885f61e07fc6c1587d39883d38f6856078e22b9f51a7490ed2a0f9e8a2e2024f8a7b3671c5243894c5fe1e03ec0a36be861751c2e8d856710f3101f4e1f1554c951e9c7b5245510a0f99514d4a7a37b7c419c8c8ea1f6128b880cd86fa98e8ac579d9d46233550ef6c199c46c9d1986366a67e448ed6c0c46cbfaab0c5d64b30958cff204665fd59a983a3f711d4e23327a545)
(k 8 12 0xf1759c7fe0787c512eb385735ed27d81f03c3fd33ce83ec1f09c7fa139559cff615cb66a71edd513f2a7294b6360caad782b6d189b6776a0443d773b38c7ab50e4771fb2156332d70924f060fb0c40fd9dcec1d85265c7b42da6444150c028e58c3b1c8d879b5267554c472b0b2079bfd8d5602a7401392d47a323605959aab553e114c1b0665fd0fd0fa2a6671ff9562b03dda364fb0d42b6d1c8ec791c8ed4f54249e54c610c8d887472bb54529))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch216 : ClosedState 0 238 (0x5002000c000080000000000000000000000, 0x10011dfe10000000000000000000000000000) :=
(br 102
(k 7 11 0x3b89247410b45faf13223aa1043f27a21b6cee4491d06943489114b44ca1ab886992305c9d5c8b4344654b97280d892d1af4a8213a2444271ee7f96bd9bb908865288d741391a7444619182528a9edc4553ae86ebc058b544d426547cc06cbfd6566fd16e2fc60941e224713f225455d9d778b)
(br 107
(k 6 9 0x29d2402119b8834a20896a6110b8996303f6a51b15a19493e372f80c918fe58010c919ba57cc888515329c020f2c43fe2302a53d0d)
(br 92
(k 8 13 0x34b3388d84202116821f010a4d545d78681e7b916990f1b264050c8933e645cb50b90c1a008dc41432cc8210ce8b875af0d1b0ff8ba7f4c86e4e858378b1d436bc6c992e916160fe780cd9e95e2fe8013d1b8be371e868f8010deaa6654c34e8013ddd05ffd9138827bab16460d81a3e10e25332a06f54011ca8672f08dc490ed85a8c8066400cca1932521e9087a7f00f3fda0c7fe009061e1f90f57754b516b021fe557cc83e2d570d4b)
(br 87
(k 6 10 0xdc1938808f87a0ca24e23e428e2af4a1a298a6827729093ee068de7c4745125360691c6f3e671374a2345510e2cec10e20ba507ec466e059c4f46c190a26a3d0b07aa21f71018b)
(k 8 12 0x5e9c3c3dc3f7da92472a49fe11d50cdc27cdcadb68a06dd45492e9ca9379f096a9370f0ae968a1a5a86e8a5287c5c7516b4fa2952c4f4340c9b7a26e9500fd4171104f48410ac6a4c3306c69c1f612bc580845bbd29161c5dd174b3606a58771704fde32192c3422ae90e2c8db62394e024508c41a51734433d2a280ba5374a8f4343bd2b6c84b10e521a5a90e22e9bd2cd80fd1a9836257164e0e34a1a1c5dca41c60ddc842c69cac0d22d481a019b8b3f51)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch221 : ClosedState 0 238 (0x1002000c000080000000000000000000000, 0x10411dfe10000000000000000000000000000) :=
(br 150
(br 149
(br 167
(k 7 9 0x17c0887fc33afc2db802598f43fe07fd7c144a97c85c601f36e07d823d6047ac3fe7a1e264743d6b0840147f6027a22e25b92c110ffb5c118896eebdb03f2eb54a5847c83ec549be44ff3fdf18782d9fef8c07fc1f696db4537)
(br 163
(k 7 11 0x144f45fe225b19ce325ad8b717d82fb1fdaec94e7114e25f17da89f8221b8ce3d1b88a588a14db69fb2b8420b274449fa6ea22ed144b12c1f63fd9b929383d1119c6e970e108e102889e8e3c665807cf08145f4b719ef58be716701)
(k 7 10 0x25475a7144dc042961175a721d141fd8ac3d7532c053deb01b50b61ff0ace20964e5a17f63fdd3ec9ba2803e514ac1fda9c14710f43ec105eb01492dc8a22c383a8b5156e9cd72f8db3715a29284542db814453706f36eaa25386fae02af80a739597e6e8a15b15d52c7101f2560f4e332830504b089ff4f59671750167)))
(br 134
(k 7 10 0x2c9d75475990af0622ae8859903cf4446c0f01ebe494b1d425ba87dd928111b0379d112ccd19d7727458773b5d5b0443b3a8ddde1c0cdd8839b1773c8ab206fee0a07c67ef7613f2328a923a83ae1a999b386e832144507fc6574191ce641d53331b55)
(br 154
(k 7 10 0x39c3c45595100ace3887808711759c073c870e317f7e74e1ea203cbb1913f2e23e02925d914bf3708f363191f3c8ab2028f729d147c65255403ec3ae64a9184538b98e246ba0baaae635a1c8c6410c28dc551977066aa512ded8761d83d1b8f91ea90a1b965c6645af38f43e5781e37e52189111b)
(br 104
(k 7 12 0x1985500aeac855ba80da8b61e03d1c0ffac86619550a423c50443a326e174ac322307d8d815ac94e554a9ee3e9216c564a1e7fb3bd6e52874ac320fb164556716c221eeb7e2d819353883e4628954ccff6388cc512307d82592878036aea8a03a4f95d06e365b1d556cc3a808eaaa3e388dc5bb88b1992307d8115575519b)
(k 8 12 0x119540fab9b6764e1d36c4699110449d235b10f3243abb6c1d530370a712654c440ecc88725cc8655c510ea98c135298eddc6bdb1fd32228a5206c198daa8ea4a4e4c8e96c8903c370a0f46dc444129443355272647424b88e2963f6d8eaaa220440dd9bb9dada293a1f0e86e2e87c0407808dc6c440d879756c01429d41b3713222e2a20a6270ff8298eaf19144dcb3850a21f2775559b21)))))
(br 156
(br 104
(k 7 11 0x589393ad611c72a8716ba52956258aa8233ba89f93a21484e34a0094a2351b12711cca7aa942528ceb8b590a58a98df2c9c49e74f54e89f01f617013db123119906a46552c432513f1621935144cc4c932b362464e1ea6b3a236b032231ea98ee08164c9dcd411235b)
(br 134
(k 7 12 0x2287a88451b190719f1c43d4471228da38e203fe360a02332962ee647a36321a01fb6281f6a90f275133e4a0a74aae27eed37325b51051a9a52a53e7a0fd96c6cdc5b16d2c05a143c05f68b366ea239c3ce24a1d8454fcbb43ce2355ac22324396c3b44889b8dac801fe328a92670dc0ff9da8a323655836760ff7db0a0ff607db38573b626fc1ff1b371da8a1b80fbed1b195955)
(br 99
(k 6 11 0x28812d2a08259d7360858a092c482589144ece2ae4e449cc743acf4e10baac48156dd53c2179d2250a25b88ecc88872d2c483b0bc488855c089c47b33b775b)
(k 8 12 0x418922ac439d65551ce20363200b8cc80c8dc6d56247c449c5ac1bb2c7a330e0f6244f9b9c6644420c2e463d112b83ab10da323105fd1d85119903b6e188b82276b70208a56225633e6e4a1d21471576b0ac0b229bc380bade2504eeb74a1a139623a027dc08ec28d913919c42785b111025b11193805e170c27cd8918e817012a82f0a3b11891127127264455c0ef944f98901fb0bc49193a3b224769d17115b95))))
(br 153
(br 102
(k 7 11 0x47113b644a08684b2650d5c2d44ed82e0d119500b4a8913a4e097330a239dd9bb87a13b330a3b274488806f7e94df272944fd71282427190c798284cc3956a26bc6ee068889da503627a555c4a0b299609e75d40b889193a51358b)
(br 96
(k 7 13 0x148232f181a9632aa882108f866210ccc5416555034416503255651943f7c6264833fc226447ca32bb8ca83524a548ed827f19504299094a1a8b4b09b532113f4a1a4c93202d2a9b2f1a8939560674b565219c58331ab28f871a50d6b29414ec4d4a4430648732550ec5153a56587003f49c84271fbb0df1f65551a2fe0c94de5629d9911)
(k 7 12 0x32aa98607e8845503f5863e2210846db03f927c34cb4a824a1d07dacaa30cc3859501fa4223c205c198b32aa872aa9dce5db2114eaa276649425e301696e31454c9d146c666a62c9c236d85221990a517523c9447928e498a514ff8022fc63a22d448b0d2647623448fb5833599488c657787c1)))
(k 8 13 0x2155083da2ad78abc615444878408a1c25378ac25e1d51fe8de2521cac5157828aa87e1ed108b2550324a03d241a5951270b225289a955ac0d87e357076ca428d4231deaf687620c290ad90e2d8d8590a514ac33438baa80bf1f288618f1cc9dc45f08c92877a92dc1fc63b82a8e0817110643a0849c9442804372a23c210894430b9164a4cb6c3d6580f08e8538b02a88b33b94c3e08158681a4a10a8938b222228361d5c598f4342590c8c89db03c62232a1d87a9589211d417238b5bb5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch236 : ClosedState 0 238 (0x1202000c000400000000000000000000000, 0x1dfe10000080000000000000000000000) :=
(br 132
(br 81
(k 6 10 0x3c8e427fb99c1f426c99c1e163c8da3f905fa1f9b58f0c6361110d44f6118a0ff1c9e70c640d2781a3f913c1ec2421f93a221649ec6708d886050d07b1)
(br 85
(k 6 9 0x61128345425094861a0e338f22bb608b5ace299081cac0387fc0de710fc2beb23843456708ac4f90a7fc7400cf9642b43514bece438dd48b2017909)
(k 8 12 0x1b22119ae4a1cb790427e10959c82bd90c8443f213b7336418c3367b30a6cde8229f96864cc2a97f42ac08fc5315efd2908e887812d4434e04af9760d2f90e8a5ad3d996213ecb543c0a29a804a790e0d675f1645908406d45906b3f38574e1883536db0020da9005e424093394b6a568b5ada368561b8701a2b362d5150e17d8c2b450fa109e596d166cb3f1fd9963cfa8c51583fc7200bcd6cd8b30e3221c1db202b4fb3660fc8a559b078ab0f02222b514be55211f)))
(br 107
(br 144
(k 7 10 0x2b670573e675f27c434527cbecb3ad141f61a7b9eece0fbdc0d318ad442b07dcf9b886318341f6b207da30255056166e228acc62a5154cd41908e580854e183fd68a0faf9b215c0b663e0b37194be0cb323e6e2b82a99a945351b)
(k 7 11 0x14a0691819c11155cacb21642cc31a8f932533be0806c1b25a50ba902c14546d26c8a6a064cb660c994d47d5cdc2985801069fcd86e250c81e1b17264af9431d6ad65ec8cca70b0d2302fd883a1904ace4533b8426501f68a2a0b8221a0343d14088681e8b5246298641a3b86514ac45550a722d6b2c34021157f61f7b9b832847469c6e1f3608804aa0b82aca0fb5961))
(br 137
(k 6 10 0xcc56ac674dec8841714ceedbc12b9c2170c67a2183154f00e2787f63a0ce1d58661f1a9f83e0143fb1b0453e0c088da8ec9d642122cc211f19a78a2336761)
(br 142
(k 7 11 0x2b0560b825707a5fd05a9582573710c1a29dd60ffa19188a0446c5c1b5229c3c718b869c66f29d0ca783011bcd8ee0154e860e56720354c45771fc034f47f6bf99116110417db219b63a529e6439910c0b63410363e2b85a9838a622ed9f899eb02f0c83611109)
(k 8 12 0x1c36a708653c191b81635284f53c5421037c20a8641f64315da87acb0d0aca9e1410914cee15b4a420b03c1a7a298f8ab08ee4ced821b505d3c5427aec55840f056d4630d964108630d9eb28ad48ad3c589184f0dfb8841e7a20959c83928711f1b9069e03ea4e40f11aed840171f3d4f1505ccb790907c0b0f918244d8f9e9c83d830fc7a1a034f6d4568f454ad388f755323ec2020b8549ea78a83f0b0f8f41741ec84856918b3d9091f0d15683918589e279bf65fd13f3c06b3fd02dd0b3d391b11)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch244 : ClosedState 0 238 (0x1202000c000000000000000000000000000, 0x1dfe10000480000000000000000000000) :=
(br 99
(br 85
(br 153
(k 6 10 0x6d292c560e03e949c15a9f4a821d13e560e0214c1c4f8493a880709076961c4b10ec2275878c06b093d2ddc14f5b4a270d03a1c5456d2812c493c0a3f927415b)
(k 7 12 0x18496871284315cfc78691e6127c240401078158573e1a008acc6b63c528ae3cad5b4fa7002125b0967e0ce1a318fa523d0e125b2fe85b0102b0d6716c56631e14a5b0d67613ac9631185d602120ae3cb6254fad450967e14c1a2183ff0d4b8fa509f1e870927cce308793d6d7c6112944294345429d3e95056c068067c01004359c0105fe2fb0ae9d3c7697d4e2ff0f8f3d))
(k 8 13 0x2d8e9be13c94a25527c117c4d8f9b861a70241f61452a9382aa98f85fd13ce9e888121847494a20793e3ccc81608ad772b54a0eda0011f092d9b8ada716c7ebf022a8965512c242d4ead9b938c24b1021ab6bb097760109711114e3f5f094dcaa670a18e3e4e23c725b1fc8b61323edff0907f85b07426045b04938727bd6220e2ad092056c8709f02b6294ae3dbfe0ff294126fad94a7a3f9102264dc9f4453808dc9f5a07b883f5b451024571e2153d54cd042647e5527c131c42d6d2b691e55330740e5f93a01a58f3db1))
(br 104
(br 85
(k 7 11 0x411d09dae3f2503d154f19a7a3f3902ac14b6120c6b8a907ba3601091115c03f69c1f88c095ce4258782336c20fe6d9a2b80302ce12a235d3c37094253905fe6e1f87f4ec3662783f43ccd2cf5c3930d78227e07e8683977102726111515b0cc068d8047ece0574e9fae159641cabad861113d0f8f)
(k 8 12 0x9ca2551f2cec4156cc7e17044eacc4fd72703f4fb31ae3f610fce41fd9c7d88cd39413d036608566cfc3f1e82734186ec123ff024b31eb0cd8133bae3e224799a449fc2847b04fcf40b27a7f1f1213cfcce1f8793d89983a3083e3d39112d8e2689e8dc9c61185446115a3e3d39112de680d271e8156093844aa3fae054023a19aa8e70930a896eac152d82a5b4f16c223884544240f70c44b621a89c8069e93e45133094aa511f613f23))
(br 134
(k 8 12 0xa90281ebb2515d445702ea45759871370a415504471815dc2a110b14a1682b654805c101a162a9612c0a1ab60445470a5aa704ae04e1e54adc342c0b415b250670a12a0aaa781e8715c66aa0542d6c13d8a141601e4ecdb308a4f4b2a998b64282d2c34b41e8589f0b0226582154b2a8f88b08661687c44288cb4b0d868961b1b9547c46145b304cd0692c461c375115c3a45a0ff7f608748120d529f3a2236161be1c6f5113d54a51d9bae11d1b4109)
(br 144
(br 79
(k 8 13 0x209b9c40ccd8e830d15b5af3e059c66c2286aef343b205324605a095c6d446b998ecd7578f023199b1768a1bcf82b450c8debaa8ae1965a4fd6a28ae4fe58c9188f3fa05042e1c592782a360acd83f009566c38c28dec8a239eb4e2024da5b68430d5d84fc86aec6e4f4b13ca23930c5c6f34992050447838c38227516042e1c4f0dd444d86866cdd69b9069e96186ec053718a6f3eaa1b81bd4cee289f060dc1fec3171bd711)
(br 64
(k 7 12 0x2b8440d93e3cccc11b26d57e982393c89f06965a8cc1ac2230a01d54d92bdb43625ad83bd9368086831b680da83655331a225984fc3fe1b9871422b78de7ce32180a886fd2f4660a228655c0c92f644535cb872319a6666b5c3417418d82e4f037d713f352c391b0d5b023071e088b6570d0101d6b8dad86f0050ce55d44609ba220a8f870b)
(k 8 12 0x10e4619883332089f870091d6a2800b6a088dc45e80a82a23740fd0701f6510360fd07410cec2670e0e93d6c70a0c56831e161989d0e88c28676b998f4278ae3c9f514395a02da820fd441fb680864512ad08bb0da8b8806a88a65f4b00b68021b5a94764448c4781aa35a3f044276b445161c439995c874113c2eb619c43b657f7d6de4f0b888d83688868aea236a081b1187010b81)))
(br 79
(br 159
(k 7 12 0x82187355c308548d823a1b6244185c8c568a14e721a1b12cac2c65e08e815412b939280ceb99856452f8f42e3c06cc71336aa06c641b5f0599bf7052c3406c78be0d15830545ca70047b520086ccda7db03217a79b02d0a967208e9caa53957044b2a9b8f44b0e41b4e01156111)
(k 8 12 0x440f15d442ba5888ad659182e1cdc66d68ae07939285691a29c4570b510cb231905c3853a5814045f1b8f43c2593f4f9a874311390763a2528a1c4182a37e81fab524629f34eb0f4b015ad38918f66c45842b858596d439d61e831e02d0422890363211c1022362a4483211c104456d4015a837019b21c8a1b8c74e221e08a0e4a1190544238714fb603fd8646223672032463a0648e1ca2550999b5103d360255116117))
(br 149
(k 8 13 0x4512152b84a41888220ae9c2d6d3c3316c2c1958822eb83c9c940b0cec5443685ad918dab14283fc81e1bd127ad87e7a1632f647e2fab5b48c44e45701e4a03f8d44e30aad9187a2dc282cad1f932d56d00437ea5e69188b087a850f50409f9d10e93d6c3c1113d6d9c2e3c85041ad6d07e46d733451b5c411b084eae04f6dd11f99c7d880aade080e510de1c1f8780eda878f330151209456b69e15adab640c39c8228bfc1fd0f3461cad6d8f410ba5)
(k 6 10 0x119044d882151b372785866410e586449a9848c53ad8946e1056ce4c2168a2db891261b1)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch257 : ClosedState 0 238 (0x1002008c004000000000000000000000000, 0x21dfe10000080000000000000000000000) :=
(br 137
(k 8 12 0x3e5f82a0707fae81f6103feeb5d0dc5106c4e3ec206efc0ff5d9b2103e6e1249c36c27389c21738dae8b841173080fa05ad4c229666c0504465249c40b58843e951b5d65175ce1b9242483fccabaa601564c2016fc05510237e175d371b02e6119d76dc172c80e920a4e298a2ee1506fd1b3b41ff495d2ba30920a6707f9c1141462de1166cceba1466cdc0147c1fe92a60666dd675a299c41f581432924e12414173120c8328b0977ac49109b8c55d418ae3e32360a8921a8d99dd6ba412b09)
(br 142
(k 6 9 0x951b8be95430720e2e15cb66e08b6d842b2d92bb6721a2d8b6baca139ac565901caf4a08add1805432e83aa6571248fb623a081687d2a1a0a371109)
(k 8 12 0x54cdd6036944fda741fb1f3712a1fd256b5240dcbfab30dfd4dd27d68fa546495890321241038c22781ff5d3515650c54f151941421419957410a8c1a5a034fd95840e909732a419689eeb0c89274ae434147be29b8f84809655187e422e8dc3f6121466345be5fd599b848f861db118371f08f6426546c4459278dc10fb9464e1b0f11c1b6504e961b215d15ada0893902d60fc84ad6d28c8a4e40b5a58426b2149c6c3402adb021a2cdb68c5f069859415e1a6127110bf02271d21a75b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch260 : ClosedState 0 238 (0x1002000c084000000000000000000000000, 0x21dfe90000080000000000000000000000) :=
(br 132
(k 8 13 0x2bc0ff6a89201bf04f907047542fc0acc8410bb82b27cb541e553c8110a54af2bcb20ff27c82c888fa57541d10838cd9f965b63e95bf0d007ec1d9f77e03f6ba289585907ec1efc0530974212b07f93e407398ba23ab460710f0d1f0742346088b63f1d211b6ee0b2517711f943bb60fd83caa18388fa98da2883f60ac1f20fd91e76541c1c47dadcc4198674441139881dd5303f64710838e8486a8fa98feee73012a2248920a4379162f22bcf144f22ba303aa20695ac6f22b590729)
(br 102
(k 7 13 0x2b566547fe3a860eae84b035744f11c3ff03f4750e57946f93e41d5d00de3205759443cae65185d30d0c960f2a463940ad1c753ae50703c59d289d121a5b2bb6204dac165166da17e047485dc1664e5acaa33449f02599a24f81145be4e42396249d2702f3a2d03fa6d23079511)
(br 142
(k 7 11 0x474a773936ca306b082212fe3b83e238205c55372394a68919568c14154564f952d190c2eba14842293f05c86460bed8e247a5392048121254dd2320dadc402903d78ed91106d3eeb470907)
(br 137
(k 7 12 0x223e53a0f8c110223f82084491f4f51838296632964c106527f8decfb9822983f465d99b06c846527a48fb086506e8f64a332cd853654910ae9be20b788c0db67dc0d8c8466c420146c4e2b491f09)
(k 8 12 0x40a8d743f52868320fe9c47dcc0d2b4e23e461c83a128203f71225525ee8e2e825c41c30974fc0f9c9876c07f54e439072303fd62547c1fa61090142932835820fff558443278461a7200ff230700ff0d51ea995743548cb21a4e8b4460e0a4c79d070b7546f9b97f747c252c440481a09072315621079500d3904a48a30483b886ec10e6231f20848cb59628930865a483848e8233900bea8f87e584a30c9470608cb20e9e0a0e23e213f086170705f548d7438e380e608f9699671d9091101)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch265 : ClosedState 0 238 (0x1002000c004000000000000000000000000, 0x21dfe90080080000000000000000000000) :=
(br 79
(br 94
(br 132
(k 7 14 0xffdcc5587edb20e2c81a592b150741aa9b58a61fcd52a2b8602824725101a967b8058de443a9744ab638ffcac1c7f3b9866b53f5014567707fee62ac3f6068af1c1cab068ac56b52407d8ac7f30c7fe8256bb9aa3083f62b1ffa98ad1ffb98c9aa1c8b2a207815e41ec46ab987ea61983c0fc7072101a0a03414a933c1faac6f201f867a721158c0fb6111)
(br 108
(k 7 10 0x30c9f2072981fd1846f5a6690207eab525c4350cab404a4b35c405ac091b9069e951241e5ff1b6c78109e0ec33d01071811e97ed2a2c83cbfab31b11184159bd995a6a308190fda785345098187)
(k 8 12 0x361c011b2c81a590f0570e2c8895524158e2b2a36a00902ad638a66b0e2484442aa9e08544aa8731caa226e21ddc5514e1ce76c819f67b86530fc8788eab08a6550661c39f3e0400e78df6444510e2a282fe1c544eb1bc3863d6a486eca02b8a085fcb54d47183fd4b1ffb288417f38ea2e2a61bafffeb14c1b8e14f1f3c07e9b9bae2220e12104b107870492090c244351a94ac0d1ba583a88232589613aa6eb0c2f97f4027a1c4fc7b36068dc9e9601544c31b10cf305010dc024f4b09071139)))
(br 88
(br 96
(k 6 10 0x438ef5a15a964f90ab462aa7827cc5183fc510384a986283c3872a2869213a1c5304f9014307b10b4aa29b589e098719)
(br 90
(k 5 7 0xc500996ee2d0aa519f3b8120292359542e9849fcac38719)
(br 72
(k 7 14 0x2889f0d023522e6e0b47fa0b83f6bf91048611dda305ff725c388aaa07ec2e029e1441a4f903f603f7462ca7808d4e28693e41fe27d283607ec04a2861b84428cf9aa03622eba0881727cfc386b40cfa880d0b9ea86920349e0ff2185c44dd12c869f62027209f21ff8b5144e8451ff46f0e5528a7ee7c29c387ec432081fd53014907ea22480b898a1fa74cf154153f73e3593c4905011109)
(k 7 11 0x2f848c84410cf43c04d7809533d9f870130661e88fd44219e80521a484b0283fc0fb1909011c70206405ac6883f601495889e330e688fc1b258c8175d01111146c83c5c64b1027ef183ec1f93cc445c05842d20c64388644901f63202d65513e924501f6330fba0c85c0cc387ef0c6b0973e0b80c08329d611109d5))))
(br 106
(k 7 11 0x168533d3911104012c9ba9d3d1f8883f113903cb2154a2b37e3447f0e3290c56a33e0fd84f0683fc8307ed0ca92a8b80ae8380127096077387004c7590dd54455c1ea78343f0433ddd1d5309d5caf0a7ba7a2c954533dd5110b34601fbbf794f073aa1f8f6fc07c1d2868599f008fc1fb43078f)
(br 100
(k 8 14 0x6eb58860fe45c44a3224c7114f528118703f6025143023522ac48b8385528a49c4510b8881fb4f83c4f35acb28430b8080fda4aac4ae86537278171d011946ea31953e1c545101ea7ee7c020fda486401896b35405c066cf4430bed889c8492c9b81fd8c9257c0fd9d7ba8a6e888678168d244f359b81937591ac11055f204d68b0e27e1c15cfa4aa88102cfa887f1ad27d44936d69c473b744975e38388808487949015640fd964f20a8f4653c15ea8b37e1583fc494483f3371a50d0145603f79e07ec14569218edd0705113887f8319098f)
(k 6 10 0x17e435f0caaa01590714c49011b848248493e1c4f0b8a612022a0560e211e68c0c83fc569e4f9528b286106939e19098f)))))
(br 73
(br 94
(k 7 12 0x8761154238709d502894c2505adfc5143871a327a59045143bb87123b5a98a287390cad60e9aa4732802e2d6a6120e2556417f4fd1420b58087ed9551b46503fa9e1929e1fd0deb515ae1c5456a28192293e5047f770458728b5a99cc558d8d6a607f51c2acf5248b5ab1078f)
(k 8 12 0x4a24b609f32a13e68c0093e42454452caac6504c085fc78b2ba920d8043e541c51838876523c4f2aaf62448e236924021bb7a3a6b36a2c0848512a838aa2a2041c259447a24f41663ca201076d13e0fd80755ae8d042d9ea27969c4554707951542d80da90455008395627ef149fd111ddc711680a89aa03a940fd8075524072bd88b61e8c473886416c3a990e30d450eae2aa1f5428ac8c55143a289271010727c9aa07410923))
(br 67
(k 7 10 0x6509e2a8f210be45150930c0109112db4a2e825950471001390380f115b810d0e2190882203022d092307a8f1b4054a1a6510d88728f0498619a5a78ce198d93d84150e4c30e1ca88da10ac4f63c3c4f2389e2a0ab0836199b61ca2123580e660cac4f63d644f13c540a87a0e22720886562398f4863cc325849de7f6a8da3d15610129)
(br 61
(br 157
(k 8 13 0xe8601d0c842e479768c210561c2430868ae07f42dab07950e2ba07524e21a16a885b0e6c9ac1e8c672adb26d0d086921151065a5baf64b61c248c1e8684e0880a8f073da315e5443620d66d0d0923a3d358ad1d0cb684c08078bfd567a09e25b48902525ae8d040d94e8c36d18a8226b39022fed50350e2ac2359047f5114c8211071acdb0e121ac7a1a510f504950620f1b3d078f29)
(k 8 11 0x11e5d0492a28c440e7b62038ab07430687a6d35a1e8c2aae834359b67d450e124611e87a33d049098f6d0da12651268dad0401e2ff1b289544907c79e8a2871241f1eda4785411076b291741201e0f2b1e1560f2a06c34555d27ceea3460d93ea20cc384918aba352a087a0a28753476b00e376b1514415876104183b58d80ea204764d70e1203fa0e6d0ad7308c3ec8470883b5832113d8f2959))
(k 7 11 0x74ccad2c4475eab9501c12b92cac417faad0e8221e8c8c02a3d259a2155949e91e1941ec403a1e8c5143849188fa30042504090aa3ca5b45d04a3c95b107b4a8209cd7462b96e548c3d35854870e2a2016b091ad846b0442b06a49ec79482a5d0863c8f090f6c440b58f52a46108cd2a2a80e2201f620f1e7a0441c2ad652be2f9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch281 : ClosedState 0 238 (0x1002000c200000000000000000000000000, 0x21dfe10004080000000000000000000000) :=
(br 103
(br 92
(k 7 13 0x3ac14b16c1213d6cc24e84eab281241edfb271369f07b7ecbfed100868f737c793a1d4b288ba5301098119b4211faa070f03402cfb20b20d4bf10095ab32d03fe2e94c06040f3dc7eb3a2db460b3ed1e54c1dac478e7540d0914c1f64a40d7b9ac02096864e1e138b10133a964e5fb0b43fa92164021a16e9c021e0fd2b4adf500eb2ad40b8902b30d6d95)
(br 88
(k 7 12 0x3e95136491f6b0ba098113a07ab950b3360f025247c9c02e24cc8f939c8af2ac9e543f12c1086ba0e4a2541c953304fabf74d812923eaa092721a3085d99b117254db46095128c175249c21da8abc35d890bb864b07955b)
(k 8 14 0xf8e8098f2ab9865ab02e0907f4ca7103fa92e63ed615594ab0a342ee558b41e8c1f92956aa771444a55071fc10931e24ada2436ce89972a4e093aa115ada8e01ffea0d13227c83fc9656922db88e85d1fc8bb87120e6f8d6012487f47123cb61e0fd0011d8159b68ba588fa748f2d96d5b98a22be5641c92944438f996d892aaef2a2c4923e0e43b1e28e0bb82647f04744c8ec7b98ee15cc94c3b94d541499298488e0e9e52453b18f0729)))
(br 94
(k 7 14 0x6b6c919426b5310ed63d6c84671df5908ce233c8ce2335908c661e7e0931e25874cf0fc3e3c654c30c3fa92b121c648c597b91e47ee89524038fe3c3ccc071280ea2e23e024742b83928ae0395e64c1775100a60a2b59ad4514d248c04cc9b892721c96a375703a8a0109198704395a48c514b501065640568bd2e61f0e43e1d530f8f35)
(br 88
(br 79
(k 8 11 0x32920ddb4933e27ad43f5d593046d071f8192fd9b47e4e1e0da6f3e0fdb5641fd89c43cc53b872158dc267d25443f0dc331b84a485d4959550e59fc1228170f0aca31b87e2982ee049eaae6fb47067d24278255c17f5cc3727d58964f82330e1f83727ad6afdcab1fcd84e589c41db40267c254f19872242b93d884e60c38c9c43c055a8050786a2c2ec24389ce415864d59e71094901)
(k 7 11 0x177662c275476654358bbb31607f654d94081fd5589b33aeecc59566b1c45d0fd9a30ce0f0feaae54077c25944679c4b4042471022da71013642db07549cc31c52cc1616d0fa30bae23333c33aeb88085dc3258c1272f49f233610f8b3f00403f68b0e22a885387012d01e0e2ac06d4368083d444987a301d5b049455d3d50ce499c1518b35))
(k 5 9 0xf95002551323e0f8202b07edb41c0799801e907edb49c7d5c0d52771a33f11b1))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch288 : ClosedState 0 238 (0x240001002000c000000000000000000000000000, 0x21dfe10204080000000000000000000000) :=
(br 77
(k 7 10 0x2c8411b1265124c8f8e23944889acad35856b6d287c1c6f9088ab1a5890b411c46e0f1dcbab60283c6e8228c7e0b5b02c7e1b83c7e2d84870583d5d609f83707267047ec451ada2c038fa09a9192a10a57dc1d3b81c22a205a942497f416a5612330c6a6a94b32c23eb185)
(br 49
(br 88
(k 8 14 0xf5b26d21cb6078dc1c2c03c6337074ff8bfa3e266a4372e88a0f39a710e0e038896c141f1fa780a8109e81070b01137071f0160e994097f45b08ea82219389fb7fc1fe1021603c1d123e5fd082870b0dc1e3faa064f4ff0c43fb8921e3341eb6870b02487c58ea1c15111f1b41e713f610313d3f06e0e16028e4da7121cdc7ec441354c39960a897a411d104bbbd0701c82b68735)
(k 6 9 0x254212d85ac42e8e87c2e8fdb43e220e9dc22add281f15145621c8ac7db41c1d2dc485a098207023320884b05b4e20d41c22723077c0b369830e8a0e86e0f111f1529))
(br 70
(k 7 12 0x1b40fd61a0871390a949021ee191ac421007e90b69ad04390a94852112056c5b03e191ac77c1c4a4e4b1890a4547c5b16c0e113916c0e11150fe4044a4e423072de184204454a41fab10b02c5b439182a072901e16b11c49243afec870fe8b61e460a9481e1f416fd88b1756c8c820a8821507299f35)
(br 42
(br 88
(br 73
(k 5 8 0x3368c3e8710ebfb21c3fa5aa1cfc7898e8c3c15208fb7ec04de94a47f49fb1f4136c3215299f)
(k 8 13 0x3d0c46ed652b68a5df0dd474251c08595a679e9c40f66a1cdc7c05839567e2640e520bfa0e3f4201c2e9436d6a84164285fd1f11812041e8c9c4fc0740ab4a1089e9c47c6b1747f610ce4bb4e22924091bb1d485a075282ef85a2dc08fc089ea8c1c2d5fa0ff1acda3d1b54281850327a7e02444715d0e412323e70814110c9c882125287c11815d0bc300e0a4080e161523e227a72408171660886f3071f5db119e376b36a1c67a28643d713f37ce281850ba4f904674a2870b124e2798897407cbccc62a0dce2efd1c46e5fb191f61))
(k 7 10 0x210b03e6d11b10151f6b0642b8258871092a8f88c28224087dac73449021f0737c3e450e546942d04c136c991961045b64137c3e321220844e4058d51401a3adb5a1b60ef871a51f1529))
(k 8 13 0x6b71022711c584f48c0a9492a3d0ddac6bc31accf3d5ea1d848d63be0a8b1a330cf460e1ac4c30e82a22c39e40a54c33d0f0c6c2c3589b918d64c88b88f8a24544803a1f7c111f47c8a8b6e243902d6b116d8289c322ca2112756d0ec2461604432711f00f9df0e54407448e4110ce08f8b61bad62582478603f8223630a105ad2a28a1c875b2301ca441105ac85952f48220a1d6c8c990a9620e52dfb1052a039483f8116e6512460ba41233f0e41292876b9f35)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch296 : ClosedState 0 238 (0x40001002000c000000000000000000000000000, 0x20000021dfe10204080000000000000000000000) :=
(br 137
(br 103
(k 8 12 0x5ff07fc0dcaf8811c1b118c372e8d85dc18bc3254496b351ac1107f04f16bb3049ab1087fcccd911712076b022120c84704114fbdc1908cd9b8fef8d60ae09aee8379f3c43fb1e2afd9b0bfe0ffbc4846c08ae87f6d7184bb36b20481ff6149af1b21f111740e1514ebb1b8facc4704248fb657a4620c8b0daec485d1b1137f562b0795d12c4329f0426e09365ae0890b08d87fd00bdaba470cd36d93759033abf71856258fb90a782a4f0483e33614927)
(k 8 12 0x5123148d68227e0ca26489c8b1fd9f8129266198c20aa791c3818526bc19356791861493310e49230de24439be0866208dd05111250e3246133e3e1986762055ac6682198c2439a8a948354f06e9fc643f08c60441cb60ff21f0c45248a28e6a0a0160ca2c2047650e0ce943e8b3f5d2359019c13538c320662d74820bb166e231208902a545b5a5454308dc7c18e283f603ec65745d0646212374123d7))
(br 142
(br 138
(br 103
(k 6 9 0xffd3a1a48050d29d267c0d0acc66e496739c921b2226f94f83fe1a36c23b208f39b8d841a53b986b123124db630acc68e0e187324c987a3aa465b110f)
(k 8 12 0xfc4923cf9186b99291a2772321ca411588a4089e963cea72c40d47a317abfb14a2919f879526ef6a9c71e7153da15d3a48b1050d1ba991b3701f91d8cf81208919334a528a08ac4229f8928ff1be3fb19f2308a7e070894878f82105fa1ace2bc3fe333887e623629d0ca71b29d9d241b4661ace364dc6c5fd89f9539f988a78135883ba928a0846c548d9c68a40a18860a1a19dac22a7e6a419a2d3f34e92368853649479f0810752a08ba6ed388663051c61a496103f21fd83feed470568ba781230f0b295162d838a59f41d7))
(br 150
(k 7 10 0x887b6822667100df993b6e059911044e727778506e8a799e66e3c7cd060ab239edc0d1b9be437f720d76672486c3ff0a2496e07d88b6c08a4fda903ec6d7423c1899b10ddc46c0fd3a4f982293f43407fbcd249983e30f23)
(k 8 13 0x23a33ccdc415fc8294302c8e83ba22863413cc44dc2b47a910aee111dc4c9b91c8f8c2308e648577214441704238dc2c37d706e0ff11c7e20cf82cee6a4611c1fa239c66e0ff1ac2ad81c50a1e429bcdb2838db815644c91c0ab242ad8e227e5154e47230f430b138ac8290a1c48b52055a8ed7122e691878a72153f53e608829ced9014b1a90f23371b06e8d87fe15ae33916951b591c47e738da9c3cc5742486c8c4508c6fcc2379823d96b3cc47526e30c4461b1a08282383fc4735412b09)))
(br 152
(br 138
(k 8 12 0x2a46c58df836670d19e9cc4675492a1fa74910e8f92c6fc0da4d3a781c6a51f206ea69d242358868388d8ac3454e7bb40546ea41fba7491f9f0719fed09fee06cff3892068d8b10d24b397e9fe27b89e1b2dd9f0d634f0a33c2146c1e9d24a74706c375c2386a9e826b81fbc358d38670b0cf6c561a8a23ff12438fec7bad8fd0e1bf49f8c634f09c4931d180d889bf4c7cf520923e18c1d0e5b0fe40fd0b47c9b60fd80b07a223e935386b1a70f)
(k 8 12 0x8f8c321127c8a11c283ea3594121442ac88857b627ad4645d862b28e11b444e9fc6159ae620f14e622b4714e1e08c2da90b47538207187d185a09462b18eb816011a971d187e18826a46538824a83a392b6a2dd041a5dda8e3c31a87d1c2ad9ae2393d645b6d9c2b2166d435e9ea51cd12149d3ddf23f90b36a27e1415d3eb99e83594736c0b39d4f0ad7a907dae56594f07e97654ac81e44ac82337e8e353776a5f83f2078479f520388c53922c8ac0e5b1fa1f44411193a789f2cb688359f7106b292d7473515))
(br 167
(br 92
(br 103
(k 7 11 0x5186ad86e12048dd645b1c8a31babf5cf5e08ce413a20e45d37232c86bcf9b84ee83fc07e56c2d9bf0859370516caf6e9195ed16eacae85bb728c6e4673861b99c0e1fe08d503919cd89ce37059644087fc3757e80f59e7af024b3c103cdf4406965c42104d181259b33dd4e07fc34590f37dd61)
(br 115
(k 5 7 0x2d8f4dc5187cf52a461b81a5c9b83fc09518dc1fa1bb08a8595d0fd84370933)
(k 8 12 0x4a918a45d07ac3230f6c4e40a9480d2768cf48d848b0a424296103c2a71a3593f003f755bb5e722cc4809712e454a40e665c45933b1071cdb5025246e2d412e23093f3c14ec9ba28123727c520a14b0ac8ba57b4468ee83fc1914d89bad1c33934495519e27a9f91c5476a276a45437e8dfbf30dfa4fd37610f231f03d5e02754b6e2331b7722a6a86fba3d6bc1b83ee88107579ab725c86ea307dd6ff83fcd527482875b01f0243ee83e19aa0159f681518a41ec44ead88a5907ea9929d1561230b)))
(br 102
(k 7 11 0x4a851b8879f90e6a460546ad61e91eb86a06905ac465386e1e0d2ecac2872b988c57fb341ce41fc8610fcd772176c0c6ce9c370dd843d0e2bfc3f90d1506f12028e512e642839dc4583fc59f3165945461a762cd995235d01a098101fcc4d995ee642374e2150fea748103f4452cee9a81babfc9fbad189a5410b)
(br 87
(k 8 13 0x3e3541104721503948e2df0cce23e458a48216d700e52413501c6a17f64f5dc3850c25208c520fb37f8870b6bf280fd1a838ae48664113e149c20a1ca4232247e35410d4a56471025249b439b865370a5c56419918371529064723741451f071238b0349e52a31c47c39025246f3e14872610486eba4604a08529bc38c2922a8a22d7437410aac85837a50de2c3741d706a1ff2b69c3988d75c403ae9068c592244ff066ffdc19d73785dd)
(k 6 8 0x350070d695042c1f2cd9216522a05998453506a37a5054a42c588393cc16107b9e3518461a30f0321e588667cc14537dd1f23))))
(br 107
(k 8 11 0x470d6358f9bcf854958dc248e614516251919c80b398128c451b85a38a323610f0cc68918ccdc07e9ac8e611559012520493c0937230128a4f08c03a7b74236b9f371f0154551a3807ece68c23371f02a0729350f03fe27f3865350547cdd67dc138ad1c278566f3e0a45430a48dc8c3c7c15d6872924f09eda27998ce6e8a0e4341196c34566f3e3082bb30af451c23370f0ba7)
(br 177
(k 7 11 0x11892119884f13cdf2da13cc4fd141b868ace21b4348e37df30c8e7c37b9447df4122c8c3c2c08c3cda8e05856059cb686816359660d0b8b109b8420362c2cc75c8168b7406efb5c3383f7dae0ff1fc9a227b781bbe06eb83f432b040f95bef823ae4a91e18ca49124f1670d6185)
(k 7 10 0x6b410470d2eac84e3517b467e1e4603fa36d110827a460dc35af5c346049d271128c8c9b3383d5a03f47dc3383d849e5438ae9ba1ad70a1b91c18848dd0418b3d6447359bae815470ce62b75d27cf16bb38ce8a721af871247359b83767610d08b89391b9ba8e668358406d191cc27e4491c2361270f0b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch313 : ClosedState 0 238 (0x8000000001002000c000000020000000000000000000, 0x4000021dfe10204080000000000000000000000) :=
(br 103
(br 99
(k 7 12 0xbfb5e19d09b44793e9c01372fd88f0d738b707e4355a2de8d385b1171004b72528ca8de5b8d804e116fac94a26e3f925416a515a169577398048e795fcbf0346f5e048e796744415479cb323a96b1)
(k 8 13 0x934e5515424929c84a2a6e2948c220151f11a7b310f968cc8926da5370d19cd7475a8dc232c4441192c4ae8372a919ac0ea0c7f213e0d2c4454331063f92bec4463c1bb58441269eb4ab3723398b0a75d2acddac2d8aa2a9e06b9d4eba2d9b88b28eb0d096926e6b8a28349551acd424332647cad0716a8f9588cff2d40d37994b12c3209e099d03a5d6a497ec034bb87121938ac4015f81b5e44acb397ee5013324744acfb812ad0cc6526ac0d1c93c4b09d795))
(br 115
(k 7 10 0x5b16c0d6d0f1b44128d6c8cac5d154248b10c78c8c111c581f6b4111c4a8f2111c2151a48af0b3686ad9c81f23097044235a08250f22c42ba10a08a7ad59807e85d186ad9a25992a219d09fb63e3f91463e961087d2a419e68c1fa222a12a5468d39152a1a4782a221212895f107fc8a1a0f5a34e45492133)
(br 106
(k 8 12 0x664a8416d21df116461c888cc8bc13f06a91abd193b160ceac5707eca9a8d5a34a811d7a481fa3f8b08b392b210831207a50b08c661b888993708799234fc103c00895b4669e1a88c4903f442875314db4dd5c2320451050ad3c1c371952d0e010dc56a332094ac3228894dd5d74193895e071099c7808cca5882992b07ec51a4946024f30453e8a8c1c3412a49b44f873723391f)
(br 100
(k 7 13 0x15608938888264f6947f21b83f5b484077c3303f5867e2262c5b37ca23f9394a31bef9441fa4215ada0e7f07f2c38904f37518a83f6942c57073eaa5072b43315fe4fdb6e8cc8076d1fccc077a9fd4a72151fc86d1b7469d46550ccda153707e80e038cc23370c848193899c794a5684994570c7cab02694449babc7f098b07f92be43f904613bb5af51f35)
(k 7 12 0x4233087a3df22d0e16146ae2b97ed24da51c38f8ab43803be0b5737c7e0b5b02c4c8f8161c8f97ed244c8fd58e27f17863894692872acda870245743d1a2c077c1922d4622713f12ab64aab98316164c9a204eece8a3390723ff9dd5024cc6e8ab062c60a4864c10b571f4b0242845b0f46955b00fdd5ca843299684956376861e8d5c338b3523)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch319 : ClosedState 0 238 (0x1002000c000000020000000000000000000, 0x800004000021dfe10204080000000000000000000000) :=
(br 168
(br 103
(k 7 12 0xaa0e6e0894f6614694dc341e4b3611fd2c44b42a9193a223e12c8e94243bb582abf93ab65a276647c459428d28aa660dcdf20ff83cdf0f8fe5a0df84ca099d6fd9ea18506a9999dbf3741ff53f837e156ced78884700d38a26e16424ca24117f03886017b846770133a220133a960e5fb492fd5e2b4e336f710d2566ac8f14564510d2aeb8892ff8cc0e30ac4514b9d2195)
(br 115
(k 6 10 0xd04ce8f9665a2207d2a2362026040d048fa9504332580f470e466931e5109d5c888aaa90812651ac4123a300d0b15215b)
(br 85
(k 7 12 0x2bac851410f16cae5a224fe21c5f207e8a6ad6d0741a50447f06f0e1c4052445cd3843cc356b683a099a0f005b55c7c9b3385b5900a4823572d87ca81a1263ca28a759478e56b689e1b3701295620092d621fb0f21)
(k 8 14 0xa3528b72a16e8d2a05a0fda955cb74607ca80ef8a35b3f0665a4382d875ba32ae54d4330430480a4914dd19571f08f491f046bf08c641fb1f03e227e1e0fa8c8f955902336838dc7c1f116086b2a07db48406c411ac803a28115a0235118ce942e9baa6da3f2121d1e512fc8f0fd8aa8f195930c0e551b449338f28a28224c8b143528241c8c0a2434b3221824ada5076d011f41))))
(br 182
(br 103
(br 144
(k 7 10 0x20e743a3fd1af2a6b35041b88de7444460ad29320086c5437111d610540e2645474479ae7472e66e851e5067a5fc151d0b249711accd24cc9bce88871133526f3a0de647471a5234b)
(br 134
(k 6 10 0x54219bd6cdc12c1e0792d66a6742c8ad281999448e82362ba2749da51517432e635bb80d4b01a3707cead92a37591161)
(k 8 12 0x13667ab6b91e39490644b370e7aaa52cc3e5ac2239626e088b41f7361e10754ab123d2d0c840da38dc470d6966e2a3bc7408cea942c91d8cc883c31aac62574079b80fda1a6d241bcd809c84724965cc59118f2c43a0ce943b7e11ad411b303723dd3f8fcdb0c5815230886137cbc408ae80d9088b08431e1ffb319c1b0ff94a309196c3cdcd723ec49b0859cf107fd24491087b091eab1875c615a8dd2406e2ff9d99214b950d)))
(br 115
(k 7 12 0x28c4447ce998a35b2304241891049d5b2323c126656308aa1245c78c8a71658a0fa925116b31e45bd42ac19c22cb2d4ce9163aba23cd6b20660c1fb490904442334716f4a2d8467409274ee428b1d611501e8e3c45b0b22b386c51919440b5b0f0d0d6822108ca30b5b4939)
(br 85
(k 8 12 0x73d6a54e59c341ff41ff95344af95a71db1609714902a0d9c8685b449ac5b57cd0826f92545f2ce6e2ba3c6122d4a72bfb2546a3082546e22d95cdc5f2185c46b371f49450ac2a0cae8e2156103e9215b384875a9d0c36d3a2a49d63610a54a72bd1b39c837c85f2ce1b370128d1671bb487091901261454a883462a15c2407e9b42e87fd24cf46e220b64656d439bac8416505a07ef555c03e881ffc4d2a0d1823572dca823d91062458b74a39d23af8b0dc1ba587ec89b1210f)
(br 88
(k 7 13 0x66a1cdca304a486ecd0247222c6585247c16c34ba61a310f466a264dc51ccae857a1cdd473251c09c946ae06a2d847c3c07caa2c669be44917c90fee53a24ae610fa30242c55e1e8cd40901eba1ba33f02a09412662ca57a86f62ae3e020cd845d430686b238323f895d07d862c2d8c217c87fe7489309f85171158dc041fba301fb711b86b83190959)
(k 7 10 0xcc2262e5407330e33a30a3c6472220c83c191f03f6195912a6a02af62124ccda28c72094905f21f37350346a0e51e66588d55c7c3c56d2a2c1101e0fd6d211f852abb68f8d4040c86a6ecaa50ce2c2ba3c6471151f5941)))))
(br 103
(k 8 13 0x478f84fb316cdc84079b944490853d54218f33162370d224372a8a86e51398b0aa9612461751e04842d78f839d1c22a4cc7a2474478ff5ce4f393844cf08e82a897a825e19db71748b10c7c18b6723f90dc3706826a44eae824733206c086e9e960681c1fc5c78238b39b1111dd5681055494f1c4247c068b2cf3a7f8b0dc495d12c2695ac47a3e5622d41b329616d1e1ef71ad625fb4911e5159162b2ce0c83fe0ff56524091bb945159f7ab1c3ca068ddbca22651fca514b58908a25502ff598fd795)
(br 115
(k 6 11 0x42418f16c8c472c95455c723cab5e2d9a8a85d55478c92a24a88490685ad9c8154b006d1858a8e446b616c2d44a308859890acac7878194f0b2ba39048d872a20841292598f33)
(br 85
(k 7 13 0x12a1a4f0097117c8e23e920dd3c37082515717c8e23e928a4789e25ae91864eb258d454873759049473cad84591ada58595d1c84590ea4e457e1629b8a687471b0720fd0de9ca309fa6f120e42a4fd0e4653c0fd88d5c94392e81faa704fd394714646aea21068c578b1620fd950e51215218f0f)
(k 7 10 0x83ee119045f205f2921056267ef563f0466f0e21cdd6a21cdd3c0d9be6833c30324607ed04d4390e43f61c8cd8a48f807e8cd0433b128c8c5881fb2a6a04271330e4450408ce8fc1fb0951e336203a9d0206823473243a790eae463e1e2947e2acccd42aa3c647d041907eba2543e3ccec4d103d0f86b1258ae49066ad0e3e258bb627e066ac7e87352359))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch334 : ClosedState 0 238 (0x100000001002000c000000000000000000000000000, 0x4000021dfe10204080020000000000000000000) :=
(br 63
(br 107
(k 6 9 0x518840f88803d3fbe42be1f6d41024d2af8483d1a2937abf462fab47a0b5621199a306c8a0892ca2559f091f23)
(br 137
(k 5 8 0x5183e125e82243ae092223e6084595469512a36492185)
(br 132
(k 7 12 0xad1f009a3412cc15d386f44b63f034bf5a421601b4a820495a42e666049c25997ce30a3c848f9ae6d105623e1c8542c0d2cc2d19ae7aa761484445b588126747c449d7301fc243898595)
(br 142
(k 7 10 0x6a18248c8202ddc82218248d6c6bb6b052a2c50cb213e56c1ca084859462c68c059c86a182fb568163612460e35d0a1683c2c16859823e5ff17d86e590bec9f9ad1460d2d0350ccb4e08c7c090b10cca09851b111dc0b4120442608e3323e220b54b460891c394509233f)
(k 8 13 0x2e4217f0371f0dc1d71242cbcd199a1224b28ee2cc2c3e17f8bec791741ff4e3f0d8505b4665b1084464ad883941196c47c41196c42c2cc7d2a1a1fb6c843f0e48cb3461fb29d20fce84c28d80f0b02c0f958502f5cd701a0f390b02c0f958508c7f034e42cbfe2fb034835a2c99a1e05902461a7e6b83c2132ae87e0b0fe141685eb86a5803cf68d2a462e81a4610a085982408842c03a5ca88e146c2112abe4610a8c1a160dc950ddf11c283721518da0b0dd7a75b)))))
(br 70
(br 94
(k 8 14 0xdc830930dba2a2f9c8673920c5404830826a1f571867a41b58aaa80dfe3e7337351986a4610c33864b391e607dee81fb4b0a94f0fde18ac38535701a018321c7e5672a23c9fc233fa64e46e9fe0c54443882c6c10f74ff0654bc8018302cace54433104d42aaa01f99373519854ab23870161215072164600fd3f0b1e401249c8fb88883849062020d98d64330a86f0862a228c1fa0587facad352ba903259630c62a2499d485f49066c61b5907d8b2561fb0beda2a41ccca95379043c217e8921e86d480d012b398f)
(k 8 12 0x431e066e6430e4a82a42b6016338f210531f4a8a34ad6ae0cc7d2a0f8a8b389199088816091ae8c2ce241596e1b662a1642b7ae02d6d4a2b844b6121445f87bd01d0e618f2964f95ba30222593e56e548ceb618004e57db4254a21c0217e0445b4d7460131e660ca25ac79024e4447c36888876d17dae1f11eb0bf890f8882defaf87db41fa42822b8831e15c39990cca371071f11b1))
(br 94
(k 8 13 0x35490933e161b92614670a9151f495f01fbbf068a34923c1ac832717b99ca304a48082747c547107791c90639011fd6208507ee8f8ac1870a65ba3e121bc3f3a7a23391b1100d8a9e88acc821a8fccc7f608f8b247cb0c0fd9e52c3c8921fb0fe9a83aa80907165573606e0e16ab670e4120e52d62059a83b04fc11304fc41d187a3f0d070f5103c839b9a8038f84b070b530920e6a720b2a6167333009359902f048c1648a07f53cd5ac4511807dd281d642c2fa48041e4d5268c492cb09663fa84d53c79371f1587)
(br 88
(k 6 9 0x16c5b1541560c387915111f4f0b687e1044b65a0e30ad687a50d0ac870f22a2207a1d6f841e4556cb54b4619954a2608ce1c991e45444875b09)
(k 8 14 0x169cc0e775b084891980352de58219412373a3e2a2214a2a16b7ae1aee64ed2ad8ccc30382d19674554a5981fae6075b9513b120fe123f9197a48f9d731477e6552bbb58b31f4a954b651c106086c19e6fc33e47c2a8fc7c433bc203e96f239855eb06d2c0fd1f9d09304552dceb28720f8a96c0b7f1cdb20246c0d4b2a8fe09688c280071f1c20e161b4a66958f065991941c8512ccf047c46c45f80711e11c20e114f1f1c227c85d185b0b38444840347e3c510e3462104266150d8f10a150d16f0a39215b0ba541)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch344 : ClosedState 0 238 (0x1002000c000000000000000000000000000, 0x10004000021dfe10204080020000000000000000000) :=
(br 175
(br 70
(br 138
(k 7 11 0xfa554ad6ae01bb3210b035ad6f5c57088121e94217466192c6b2ab64608d89d6b1528226b091ae356ba307e2200a1c87df6d210571e44b58e2db3ac0fd09111f410346e4912c0e02038461f90dc154cafa5c380205918245f0fd323e1f8242d2c4403fdbc4b012663fd43034923cea4060c03e5ac0e56a237bccf22483fd4f633843fd43002a20d2b8f29)
(br 108
(k 7 12 0x1f6f3090dc920dc5043c28b01fa35092b013c22d8b6fe0c8dc1a091dc516c5ba50aa9e538dfa6e2a8042474ac1fe2e81a06ae801eb06caa6e13c20d836120daf94e870dc6c3714284171e521ad0e0fb4796e941082504463a5752088565d5b074d68251a2c8edc33274446d0e812d68252a2c5509231544f870123e0b1129830df21198e916461bc322b8f0329f0e521fb)
(k 8 13 0x1d0880832aa2783ce26292cdc55190569eb50d68211144f2966f520653c8e08e1c226fc2ae068ac10b68826a6e08505c40896a872a28ad62cb71c2863a0fd80ff7090de68c8d6c515ba0c3a0ca6e2ba9146dc458cc1a083f643d885b95528b71646ba2a802289981d35232b152a25516cd62080b68572deb8a46b41351040fdae851a93ca5919b81d07f870b58d9560c1fb190907a5214c3d0d5f210842114b69581a094580b6d211e4a4640f88505c4124875c214585612821083317623c83c791903f6792b29338f)))
(br 137
(k 5 7 0x33238571f378b10a6eca08cac6f460dc352b2335c83498509)
(br 107
(k 6 8 0x28c6a1b50421b105a12264f68c8d7c0895ec437072122257410bb460884a9c588468c491b84cc8190957231f)
(br 167
(k 8 11 0x162518248c089e9632bbe072824581f46467a21199f851919e8cc078eca9a89221092215d1d0e4092ba08390dc252439b1235104252b8ac4ce3c1d024e41512d8672464781e195d1b87e7362223e4e9fc23a8c1302211d23c225b39057459ca8866ee9c88837a30494295395b2308b395107e72228fb10b1740d0703ac15d11646726e91c254403e8c42161b80fd4b955b02a8e3720c3ac158ae85b21458340d1bd19c9ba1b91f2afd26502965183f42444cd108e6661c47d160917c8459a3118f85)
(br 177
(k 7 11 0x5f248dc0a8e47c39236b8683721328a92b1c868e225aee2c835b8da721a221c26f82151c242654596e759586ae8e9283715d486eae10c8d6e03874ad74a345825c0a18ac34e5441b50446be1beb81b88908932b0a2dc346b869c8d70d0ad268c8b109b85ad8920e22b4322a488a435f21092174605819bb158f8b35d8f8cc490b850d8f)
(k 8 11 0x570742b2e9c8ae96b60e514be10b8928729916eba09034e47f61cab83a2347510da04aec7d048119c285f810fecceed124b346171e2e90a125706e0586c495c96b606845aea4c480d0857d742127e4dd5c8e4a1190424834e4d727e4dd5c09475103e1a04af946b209217460ac7c3449216fdc7d68331ecc81a5f8116405e1868be5908c352d6c0e435756a10a3928b628c3cb17122cad740b091521a4739510a304a2d042c1c8bb1f71410e23f0ab1110841a8b338f3f))))))
(br 106
(k 5 9 0x438455c19aaa1c22ba2b844e41641a1e6606b884229311c92a211481e5d8b198f)
(br 115
(k 7 11 0x12825188a490c84ab8235d1062a12048fe1d154b1105612395106eae150646e2b09046579d0eaeaa80c8ac866aa30645612ae06d2456f592cac84448c8562e3c3702d74174c4a7370b210dc058795d18ba12205b40a8966f8a25958c34319cba374b390b0d5b)
(br 94
(k 7 10 0x6419e10ee4137a9007859661d1c00716a4dc540d0082aaa12e74441136c966e6d95a88923786b3549451c432be0c844a2b3060fd8484906ce81e664e9885459167ac592b514d4ac310a8709abad64ac22959c21e321fb8f)
(k 8 12 0x211521c06256e64238412362b5706692598b8f0dc376f0c46e394304ad8594a109c964210086400b6e8af80f190da72023e06ddf21010cd640951866079ee0fd16d215f144b21cb1409195f1b4047c1fa3587eda0a8fe1855332043ed66a8216ce4016720eb68601fe5f016b72aa55d17c5b088b72aa50b390d0b66e088749d5b5d8b096b7104741fb5b314562a004740bb75d00d3f0f03f6be0896c2c5d1d66e86027346288831c869245b04545142c2896f3407ecdd9cd103fa161907ed257c5b28ac8e107f8367216ce434a241010923)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch356 : ClosedState 0 238 (0x100142000c000000000000000000000000000, 0x101dfe10000000000000000000000000000) :=
(br 148
(br 176
(k 7 11 0x10e03fe5f91c607f9a9be46c438297b438ea82360fb4f1f487156b97ad72fcfe1f6ccd63fd03fbf751292fc83a730b55cf607fa66873dc73873ea083ec7d8335c3f97e43fd295137c898b21f47d7c2f99a1c8203ec1ff1f156b8fa0a62652a22b90469296b0a4ecbf219a1c7b07fa66877317c8a821f94905fa0ff5ec9a1d41fe3a9f78504133aceb07f9d63fd1b5101)
(br 161
(k 6 13 0x17e49b5fbcc34cd92cbf20601ac7ca25e0ff5cd2cbf3d21aea696ae3489b7a07f8c0a02f60ff0367b07c5457d76fe8ae10e6a6d297b37c86ba7a58d21a949046cbf20fb1167bbd15c5457d783)
(k 8 12 0x2780a0303fc05062f9c625b8c1fe02362280c45bb0e2ea454f1ec04c46bdd8960201f6968a03ec17e49f03e5bfa3e45e141afa48014f4182083ed3c07f808d80fb0087b07f83b06de6203fcdee1114a2411bdec1f618c1a4f8845311a46c1b35c8a620622b3c07d8da7a397603ed1422f081524104bf3c20c5ec1f6005ec1ff9e7181ff5db36f1f3030825f9e115c057b07f8d20df2f66a07fc8a820fb1b59)))
(br 133
(br 85
(k 7 11 0x4fcb7a288202378f743c090e8a2604ff4513016717cde35c7c678107f68a260f914046c108f405f457c87c17ca61f456420b98c6522b9ae731fece8ae295320c3f3318d04545f208be07f4f45f66b882cf6643054f)
(br 99
(k 6 9 0x27e5d68a4a12c3a8ade7d096eb1079eb47d0ffb3e673d38808cfe9074821f3fe84e1dd6a2882e29e00b3e4a4f5f)
(k 8 13 0x260d8820221daf3e6713104529e0d8e7c50a46c86b2348a25241010527a5f4f0da8229b483fd28948996b186636a1d04f321c142a5f9bd4ca47b35d5c1335d3ccc29bc8dac60ff40af6525a1edbc144d4a4820206c7f6eb00adace261ec1feb1b69ae669f5a8a2b90e02b3a08257398eacf60a8d86a5f53290151d332b85e0ea99484a0ab1a0fa8312c93cccae0141c0573015042a2f8f66a1f8ea994d68593fb14410eb199873057794da4f33cdfcc6520a94d5c071fe5de348a54decb40c3d9b504098059c1f1b6971)))
(br 143
(k 7 12 0x92178ce0a73beb78de0e236de49f76913c494b05f063301469730154c532f7b6f851ce66279f7140d9ff41ff73b7eb8833b196f633269487682658ecbf198768235bd97c28797994cbc20b3883ee20a482858299997eba28d20e82cd23fd0a4d29a41010a4761a40aa6178520a691febd8354a9ff5966293607ce2485fae8a66149a5342f0366ad23b4159)
(br 113
(k 6 7 0x925f01f052f01082ce4f0f6b602a0a48589e1ad9c13fc7ca286930a13451208d8080207c049c8b6b4969)
(br 108
(k 7 12 0x2c7d1d8e83a2792426173a05c38052fa7816fa2e453318eaf8be450b428a627d74902c31968e8263b5c94ac9984301ac8049f009149f5f1f4769692198ec1252c2d5c05a994898148867ee4291317df4779e01f772249d86a5f0cc523a27d60210b35a549fe33731d88b31cc94ca4147c1307cec59099f41f3bcf29427730541)
(k 8 11 0x1642c949f8926a4e8927d531f0bc297d0b10c2ca1b497ae741016fa49026f624d48927d635f02616b19be46343592904ee63f97eb828f2633481643e0ec692822981f63070920041d8c7c53831d1b48e31a4a0e79d83b4f11469250695351435906c1b0ffa541b2ad021f6b5f492e5961efbc7b532f124ef3c5f0cebe9e146f63fd1e6fc692f90d44670be8d05649f1ac3fe950f62fd2590514675f490585))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch366 : ClosedState 0 238 (0x142000c100000000000000000000000000, 0x10101dfe10000000000000000000000000000) :=
(br 148
(br 86
(k 7 10 0x3ff77996297f1c46a2bec2d39d72700c6f95e8ea62388d406b404cb4bdc91ff8bc0fe95e0081cfbf853aa7e5e8a26bd7b57b4d51c9089a7f6af186bcd97e4620103e5134c90fff8c35d51e80231036b)
(k 8 14 0x1983ed3cdd0cc7fe0f90cc8201a6da5fc348783ff3f8f9720b34998fed54163732f52a7089a5131691bed2cb6b1d0f4bdaf109764f2fc8066adb8d5b71153607e6269599706748741f25fbb49e004778427a6c740cbf3921c5ebda3d0cc4d97e5040dfc3ff5be07d9f84233e5b12f2fcc3399863ff07c8661eb542aff914c663ff6307b8653b105327f8f8531f0f01fff180c2a3e2e53cf4cc0ffc7c7a82fe524e816696ba0c3b42f5c3eccb93b406a6a21f42cd26602a4ff09d6859dc8a8af27f84f5c152994f2803536b1f57))
(br 142
(k 8 11 0x3c22bab39f44d8290c050150e142199669f3033cc860a62b20284583219c8214521ba92a2110da5c40421867bf21f5c28030121b89de533b5a4fa6203f2455fc19628672921e64b1d451c40ba34d94610cdf4869a528d363a3ff07c84b03e41c071fe80b07fed34a1bf47537140590435290700c9a3ac6149a419d2d142d5c711a80a2f8507203e500daa8218a5a282581d684b03713ac5e4b219b7b2b)
(br 138
(k 7 10 0x1a4b16b8787b35e4b2c0169311ec0b01e17a2260143c0b6720c03d8c2d0d3dd4010297e060b5cd4a86d2be708410710a782d0b20c1875f10795be83d4f0c4fa3aa7db97e085d53e7c4f012a5620d5d6fc754f2de8c2115d5216148d6c7b43c9f30c00bdd88ce6a4ecb0429e0f750926a1fa08a30b0f134525)
(br 152
(k 6 14 0x24ac9144927d149f0a0853dd422828672f852dc0a34b3b880aeabe1e20f5ba799be8165882f81aa7bc56b707c8820a5e7d6583df7a756f7ed207aec9e19a181e21457531)
(br 158
(k 7 10 0xd2d73b43c03ed96ed0f594707d060f1a46b1485998b31e98c2c31a590babe89a419ca4125c3edfc0f57005456703f2051d51f7e25907fa22b3a5bd94e07905fc2287f4d63fd0ea3a694dc503fa22b58690fe9ad341d1a48ad7060f931)
(k 7 11 0x5bdfc28540aaca3805e704edc4f816e4b7339797ed30a008d676b4b3b8819cfdc8661f13155f3cce5106dc59008d6bfde0f917eb25bafc1f22cf6b486959cb1ac01830334f07c8d6824fd0531162c50f00a66b20cb3359ed004b2ea2fea4330cc1ec414c44a8b10533b9178e20140ccda46703cb10533ac866214f755f43))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch373 : ClosedState 0 238 (0x162000c000000000000000000000000000, 0x10101dfe10100000000000000000000000000) :=
(br 143
(k 7 10 0xd620b6829109f8792a2fcec746d1d876cb352900c763582a0ac84319c94291cd040cbc79219d86d35a0806791b4bc493b29055f0a4ae388e22b07c80fd2bc84533fed2f0f77a292bc78b8e4a09a224af83c2bf121050b1cc6b3d8077bb90501f2c3c964560e76018846f51208d63f7b0f6061fe94c763b5bc5107c958e907c8a2f6289644ff87fa8af2b105072f85)
(br 145
(k 7 10 0xe48557cf8032e81e1b25852f0a4290421641c919c4149af3901b212d9042c522a10836ce0d87c28280d87a181b213180805790150d3c02a1a0c67cf2c58d74174141fe0290c6c2963493b)
(br 146
(k 6 9 0x29350ea24594f8822905016ae262a108029f417113c2b17e0ee292248e34f18c0a923e8a174826a1c2c6923e0220ac9d88e10414079f4f00f7e510ec6305415985)
(k 8 11 0x24ae9d854055f974830ab22081f5e008821e4ecb0f66b36a28a413d0515e22b88a821e16267210a0e9e228d821859f01682571d80a3b0ac365e421e15c43ae09cd41b05414151329c36085bd624fda161e92174830a151da4e430033fdf8803f614d7b46c3c0526876855d15c761e56b28e0780b0f03e146c7115c3c4c428d83b148395c3c3781ca40b57132b014b1828782b0d8285257133908413417110cae588298cec042b9588eb13b0350797904142b07855951))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch377 : ClosedState 0 238 (0x142004c000000000000000000000000000, 0x10103dfe10100000000000000000000000000) :=
(br 100
(k 8 12 0x124025162864064bf26fc2880c07c9593f41c7f168620e1a5ddde2d27c856711dc9f2449dfbc7d2c8c41c9fa16f98353897e48288e04cadf43338856eaa25e9ac5232c60992552036ea02b8af8c50531030be7d33026495f7117ce574179a51c3a9a41f2621d41ffb32a84df4adcc551c57c625b93e011f2ca783487f7dc0f1c57edc2acf83cbe3e1f4cc621959ed0da26270e27e6d2f4525)
(br 94
(k 7 10 0x758847d630c4be06168c8be1d41ce43b8ad077b03310b464d40dfedeee7a978f6632d2ac56e6da1a4b43d818f4bc491e8d2b9210c477bdaf81b99982f735f9960cbe82b510cbab19c61682d9c510cd7c37fea4c43206508e9750b070553)
(k 8 12 0x1fbd80640cd794bc3535ad8124ea3155af0b625ec3edc9990816c48fa757707d39af3ab987d752fbd0e589770eabe4a97df5cc8431f78b45e3a87daf5c9cb9ad85825169985f713a8c56c239f4ac0f58d4c5e3265988193eb19cc193eb7bade8fa318fa316f1f4620e2fb9ba908e8390c88e7d1f4e4cb19630848910ad8283a2143872315b6f77062e25b2f11cbe3e96e1b311244a435f217369)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch380 : ClosedState 0 238 (0x142000c000000000000000000000000000, 0x10103dfe50100000000000000000000000000) :=
(br 99
(br 159
(br 145
(k 7 10 0x2e81e754306cf23aa1b98521f05ab8f23aa195c0641f7720c979d5cc3f20a67c291e4c4bc1e41c74527621badf803731ecb32f412aec41539858ce0df89e4a414e10a4865f90c33299f10c332905b905272fa0e8e607293b01ea7437563)
(k 8 11 0x3dcf189661639efa313d0f29c1e1485514551e9c4047c055151c7894e1e0782dc8bcc43129dce1e1880be85845790c8f2aa1cdc4aa8e1cc0b720bec865e17e6f1d073b31850648e07857e21eee4148919979881e2ccc417f87c4807d3d98a92a4face9dce66fbae58827fd6a29c414b1aa85615d684a2b0579ec67a14aabe85227f88220a29c477a763192b43368ab514aa159ecf41d713175))
(br 164
(k 7 11 0x1e44fbc8ef039d9c544041dc5ede2d0e4853b0751490050f114e33eba0781f2a714947004360383c1a6cdcc0f4e563aa14d2e26224875074380e176accd0f3e008bfa1fce1767c1e02a4b18754f8eb88a79f03e9201051b5f)
(br 169
(k 8 14 0xf203a569c5067c642bcfbc81d3b18cceeaa20200acef200f931f09ae318fd380ff5d0fc80a023233a8a48490ec6c644aaa2e8bb3e176146c1587e42f1d94854b313eb87a38675d05ebd14cf99c94790bc942a12948789f1780b73148287e40582b3a4af85605b78f63d82ee4d705d7828672511c643f2b1dd660f9214163fed02dae852ccfc14bc1bc74fc3783c29d871015ec043d80b79ce7115bd6f64a19d2c672f2b7531)
(br 174
(k 7 13 0x7f68150fa74927c4107ba808ba0f02c3e295e8a71f1527f5d24791c436ba3a8ed8c04642e8d97ad7490a5ae1e8e1592403c190404008d8798833d729c041b0f15ce66d1aee6663b5d0ae5e1e4d75d731e34eae96563180f2b0ff8574e29f5c0fcda9dd5540ed69779dbdf40558c641f58c649f790106ce254b54073b634915cc6065e8e263735d5f)
(k 7 9 0xbb0aaa29d2a710f470710f19379ae29dc5d41e56620634e55850a462d25694e5589fb6547b13aaeba48332ccc5a420c74d2aa2b757d0ecea1b5f40e9d8f60f94bad3d6831755535cd32a29c6469517101)))))
(br 94
(br 169
(br 72
(k 7 12 0x4a621ecc41405989597272128e4ab0d55af60a0be84ae1418819bc31251d4e45697c3f5617f9c2537c827cf697c49ad317b0511d5a2c91cdf2432ac7e62566615ae47975150cc5f3cba8d931cb03f33051e479e9a11e42c0c5bfd20b625ea63c98c2b3c83fa1ffa38631ff9dc6315bcd68ab1fb13b)
(k 8 14 0x3f17c2f596d0cf5c1f19a486df70d85fe199f8781ecb1d8f251750f2ea3b1fff1832cb01edaea3b06d29ab8eacb631904735572b01e323128b78ea1d53cd4947fa0fa147607a1cd479399723b816dedd50561e369d476828710a5ecb00af2eaf63a814179d54dbc6ab69682b755751671b466169cc1899abdc81918a9e581f3dc288e3114cf6beda2c9cebe6b8fc3f6babfcc4ccbc33989e23239c1409b6abaf81b137892ba8181f99a1db429ab8f85f871accc5f1fb9079ab3314d66160c8fba8196f3b15))
(br 159
(br 133
(k 6 9 0x5384c633d365541981ac812d3858a767033106f0b2a9867ac6fa06c0f2fd9c3307dbb181833f73383d0d7c6d2f83e331307c6bd98582a674e778b47b733d19)
(k 8 11 0x2f8ac02af9e45402af9c82cb5d8cb44a29ab8c8318c41c2cd51eb68637193ec7a1c8a60a2c95839980a03fdbcdd07f458c55f4330ccb48502cb267e21594e62398ca583fd166fc0cacc39a87da7738781c8558c0c3901ec76e862b82ac6320ce1c7931878c6191fe8f37e0abf720581e193507e7ada1ac0e6b0a58816b10fe0a2b77c9623fd0701456193d01e621910d7c0cccbc02af90a35471cc642acf45f1f07b13b))
(br 164
(k 8 11 0x94c4be0a817da158be471b17d8ecc3c01e0a3f939af8f892e30b4e67a18849635f033bc595c9d4b454cc2ca3833030b4557e1c71a9803051fc801bb806a6c7de2ddd40a3900daaa65aa200964be0cc142a391e4b21daf97f58c394285f75152c4ec6c0101564538d988f2597516276753dcce49055fab04963513c8b20f472b0e4a1124621618d89796276588f25121d7c2dd447cb5307)
(k 8 11 0x1e85415178b13f87fe6ff536f03e99b7ed813bf02bc90e41198b2790cd9b1968766d8ce03104f58f74792f05619636d90ef3aa298ec3d374d2b903331ffb980cc39a84fb0af55b40c93ec63158199817c0f947c127b49f635819985f0311cac031987531f4ea14c7ee4555c632ac27e8d85927ea98755f63030fa3129d26ac7d63076cb3118df54dbc0083d8c02a4806ac25d3afcbf3187a9bc8198ffc1f223ab94e0f790820f59632b07))))
(br 89
(k 8 12 0x853111c85313ac8eb3360c42f6412d585ac62b01feab1598b682a0d6dc2a8e0aaf8c43c058f70a398ff680405a17b4c43b028aa48320513803190660607312fd72c41f4542d6c039a89c330d7d5ed35c0cd4bc44f18890b0701e162afaae01ee46b6a93815867b754be140f25d350f838e83107853b4f007af8e9d819db8e42a5a078cdcc3b0707d83b87a38c407f3125e4a0665e27890a9682ec29789cd2e60be142f8fa14ec1fb47700615771fc8851fc9ddcc08e6a5f1fcc2839622f9458c59792d0543)
(br 84
(br 159
(k 7 11 0x356d411ae142d388d7271fd89987614c2d5c0b0644a6a821d95c6b411feea83bb3215ec41af8ac4a79416706af606462de2513eccc0b570197327e96e6498df8aff19cda4fb0519c32312541031ea6a2fb887eab6b86f1fd0d4c3897d0c16c4cc368cc6a7105411c43790cd6c4ec1c038867e660f53507b13b11f2d1094321f9413d)
(k 7 13 0xa26597ce20f0a1d402a89885de831712d8a30ab16919c0e2387971071d05fd107b13b1c5620c4934e249e471310151c0f24afa7e6bc75188ec56164df26bf897c141fc7fe9b1531d8ac0b1688e312fd882a7e471059d23b3a4fe0b63da0e04eb231b1249e8492ca38e25924af8e22b310333))
(k 6 8 0x4e0a86d017b35a08827310c1c1d2e44ee62a6635c4c192738c39077d04f6e0106aad19d775026327d07d0b635f15571ccd5ed718f42f9e40402afa1838e219153b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch396 : ClosedState 0 238 (0x100042000c010000000000000000000000000, 0x111dfe10000000000000000000000000000) :=
(br 142
(br 168
(k 7 12 0x146b20c808d81922f899bd6459ce66199b13032360fe6fd0c93f516260fb0132ca9ab8338bf44c429c5fd65ec371c566a60c51ac80fb58b2526f90befbcea3102bece263387197c8d80b1831f3af8da023894601631b114e2b217fac012fb188ff45672501f61645fa7881878a7fc0c2fd7f07c80667e88ff7f6343)
(k 8 11 0x1b0eca31317f8d1131dd685335178edac0101cec51ac8049c669b744d23beb7104a09fa3752ba1da587d13084fa691bc50597d34a986abd35918ee0cdc20cc6cea6250a57a4303702ce26419b88608ea4534d2bb180ba8258d845a9833706c07da7d0c04031521f93c4becf0603ec0f9434908aba030fa51cf9bf60c03fd4c71254b19dd61ac1c1f201badfcba8626720b26e1fe0c96631337c80997e52c0fb1fcae3f97e60c0ff4c33f97e44d8ca40da6cdc9b24a289607d9dac6277a0bf227ef181f61d46c12607ac4d8c042f3193e75092c6cd137f4319))
(br 147
(br 145
(k 7 11 0x18cec2a01952920fe48121c0e3e260cc46bfdc363050f78300fb2bf9c7c4c0ce103ed0692723dd24c5653700fb233b413f709e010d93fc573d8983ec1325b0d8c7c64318d9060ab1a782a679033fce670375)
(k 7 14 0x13e3e33c3663037519d64008280259cf05c630107fa050375e70cc01cf00ffcfbc5a402593a83273828d21fcf20c0a037547c8fe41673cea9e3a8fcb607052f0536900ef93e011f04edf90043feea967a1ee230bf10c6461d9b47c046300c14830189e07fc6f9008f83ec65644c2701f9738fcf8f2023840fb57015e42132d4ba98a8326c5fa03ec642bf08a937cc1906bac5655937))
(br 107
(k 8 13 0x2cbdc5f2c83ec592f91494021140163072040e3dcf3b1ccc6af07cec007444c1f3beb09e8a2580d7c02590515001ff46131f499f07d46118923e6a5089808278f818f607cd46d257ce41e86d1a8f898084f01fd1aabd8c6cad13cf47fd9f1f0ecd3eebe688ec4eaf1ecae6a8a13ac8c8192cd983200c7d640215d679cd40fd9825668f9a86a81014527cce0147c6c6501acaf8192d02f44ad45032ad992cca13556ab8f8d11ab68323e2849fa536719c69f71b811375)
(br 102
(k 7 11 0x2d151cb9881732308c11b689e88590b56862593f0cd1302858dd78391ba290a028dc048cb24e062063fd3a479df2c82850f483e4f209fa73452cae8a8ae5d232f16447236909e2fb05417db3d6855a79e89f03ee335cc2a14d2c4f0367271567a66859a46c059c5b44f210175)
(br 152
(k 7 11 0x27417a491872028c451805244f445915eb47e0142c6ebc8102fd7f1c5e4dd74bd6a414bc319c5b438a78c485d41c390dcf5052f0e446d2d61187522ce88a492337004013a8d86d014f3dcd26d59164a94300a4863249183f47c89fe8a114e28f9596705004229b8e20236114dc450167042ea0099d153c0104e7c3545493927)
(br 157
(k 7 12 0x191b8b8f5152848cbc193b07b566d0dd5a3d217506415368d4bc318c9d8591905b4b58921d87fc6a6d0938e09b68d4e41307fcda249a8c8364313c640f83f4493383e0fd4cd49343fe1d8c634bfa182b893e26d650c03f66cce69054846cdc6719c4c4f94d5bee27cda1956691b7527)
(k 7 11 0x490c8531f1a8cd1f40aae149c23206144dd9a84d4bc114bfaa3850ba32491f0bc3e0cd5ac9d8490ff84cbe1947cdda43104fd318ff5d4311b44d40b3baa982f09d493c2fcf1880da783e44f632ac4352ea2a1889e4743191cc592705459050da8a325e1a83e5953696b03)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch405 : ClosedState 0 238 (0x100042000c000010000000000000000000000, 0x111dfe10010000000000000000000000000) :=
(br 142
(br 148
(k 7 11 0xc61660c2c9a8d8ba4087d8c4cdf2092592fcf8859830b26a363ce0c2fc87fac6266f92905a81ef036ba5e57bd00a2601fd9a9a577cc2b83fc3a9a9a4bf3c62b83ec6c0a664ae3fd19636134d0a4aecbd5630113447f83ff07d8a62fdd543)
(k 8 12 0x20c0a0140438ea9344d8c1b22849a9831ec7123d48289202808d6a317ca44d8e640286753378308ea65908aea34f58d2e2021a9a4dc6cbb1d46c32cd23602599925e307ad4f98e31b06ea49405ba9526f063d6a4172441b8cdc0aae5e35817e946c62618d9d24e41a9a46cbd3cd9d2422b393e924a6e2c9ad466580b8ae8f1493a826393a87fc01098265f90041f7d6053f15947f85fa0a098014d751d7af1409f9bac45093e20ff395d43))
(br 107
(k 8 13 0xd20b66435533b0933e2480863435f3902545353480fb1248a4be6124c60f979a98f22677586c6860a6580026a13e32d6300516641300a9865b196a841686ea6eabd326b0bb4a66570c9dd35290f233ec2f9eeeb193c8e5ab62a02a015eb183507dab9683d85f99c907d9a94801350d602349e87fc67ac836375ca1d07f9aa6ac6039632c32d64cb4f07d9a9be4cb17450571f5ee0163dd61a3fc991d3246b633d86f95707d89863c30e83f24c86aae0fb5f1f19)
(br 147
(k 7 10 0x16bc4c317af85dc3178020aaf898bf42e83fc832ee1883530a9744d8c0985f5cd7f1254174747cd26f3e010bcba155f490831f26977744d2ef28835dc31359226b189af65e99e63015d1d19)
(br 152
(k 7 13 0xce27f8cb2b83df82e9a00217db553e5ac620c3fd26d6a28d6e2249ac268923e264fe7323883ff4ca0c7c62cc87fe661c5d78a9a8600a92711f1e4ae665e02c939e02fd9f49009c89f4502fd07e67d24dccb715d)
(k 8 12 0x1d2e8a643215741c0b1a4be35491a434e49a8ae0bf207ddfa0f257c643500fbc95f34b88f819327962c35574d02f8ffd0d34f6324176315038f3537b1e63a8e97c63355306f8a869a428c62e03934d4d2ba36b66595c19388e292d61da2d963a0e96c4c8e9e6e35b1febd8a6191cb165727043318cc58e8361c5e607cb1a998a86b69a0d23f8661938760e1da841b196360ff32d8c64741d1a85c1318e7e84318b8582617715b5d01)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch411 : ClosedState 0 238 (0x100042000c000000000000000000000000000, 0x111dfe10010010000000000000000000000) :=
(br 84
(br 142
(br 148
(k 7 10 0x59a4c9293a4fe016b99a1b04deca4fc3fa1842749deb9380223a180223b2d0c7fe00e488efe00ae8e9ea42bd86b1626c920df5c0236cd35c904c4589f49fd0c2c804d44317e51403fc6c23edfe0c1b1fe6cbf26e05816812fe81669b300b6f7ac295cc9293513536b)
(k 8 13 0x238bfc5f238d87bef1d8bea33d4afd35536b1755219d5254b795307e60d8d63fd79aef7833f9a484c06c266a692fcae816131525f9494b1fc2fca38e36b2dab9423e85d4c1a98ae0eae9d9b952128868fb0063fb65aa7cfbc0a40c7f6419bc2903a92ba982bb7b29dba8333f5c8b42383e5927f2b9a821036cecaea1f9accda45eba8fe661606f061b8d8e9f31377f803e943094861b1f89cf505b5bfc29062508e65ab7af38265720ea54c851b08e033f7b2905))
(br 156
(k 7 10 0x2d8509ab59b8336b190a66e711ac6419b58cf06c3fe0fd5b150b0e2d65b691ba1f91c43296070265feb054e571f306c2632060a82a961a46aa6151b5b12c28b63e8fa6e6606fbca70a3e804ec0dde86783fcec0464e506c9f237c7fea609f3ca530cfd47f200879a39981f78162101ffea6ff151d)
(br 93
(k 8 14 0x536593ecf4714c19cb14d1c7fe14d1dfc5589dea2a3d7a54ea45302c5969710ed535922988bfd0ff418f3b34e23cdff214dff24ff1257fa1fe8ffc1f23345f5338f4d48a87f67c9867f2903ff07ebbcf321fadc8166f2287c229890d65afd20a2c90c9b6b8988a623dc4f3465ac72b5cb2d61d41f21141f23fd0b2456bf3ef1567b296b83f96b35c9c1494750f9ac00f2dd465590cb520cbdaf9f81959194a903751d03fe370644c65e7d7084321d10632d6d20997c4f1d2041c20c644c6e5f6b0b7d)
(k 8 12 0x52270ec1669006a6324d46c7f71296b1ae5ab95b00b313a8654ca9151d8e8060d8520f9250294c761488514d4829d203006d67d29531e4ee0c1c2c8c853e9712a4851d352e2d6062506476358abe8351905853e90ef25c41521485716b0312df80e1d9386594a98f254809d8e80280d4e1476058a90ac71a8c8925f01fa366380b8b593fc7c14c3ee2284dc01a9bbdc44b0f59b37f818c9ab58007ea326a5c87dc5ac755b69003f4d47ee21fc1f63225192ef00fd3563a9b89061307e4453119036b0ab1b3505ae60a535b857b))))
(br 108
(br 107
(k 7 10 0x17a331f4ea272173016752116414c4e05d4cc1f0c91c013a97c842393d14be3ae288af25a763a0b3926a198d4742f8be6ff63027a2a6da18cb592099f54c2c4c94f447607f58e00b321fd50ab4d7247c5317c00cc9a8f819990a61b13811d7529)
(br 82
(k 7 10 0x16ad853a9033e80d81f78a635b085f674271f654764085cea4c809f4a42e476921fd0eeb5ac7c4296dac173eca8010d8b9f4842cb5c6cfa0c89e420276ba2c97c2619d7c922f926a60477c0b586bb919a633f7513a782e7b915ae268e41b14098ff58cd63f906630304cbe3fd4f7d33)
(k 7 12 0x2b8f80b47d5c2c1e8164c9e99802b1af8f949fbe87d0194a74855d102a503ff5729b902df4cc0ddf42c762bdc9923b2bd281b018b806be3e8b95706f5a7633d709d730a96e61d8059c52d4c25c1aff0f241ff95c5f258d726e4a47dacb90b9730b5d5b)))
(br 96
(br 91
(k 6 9 0x103b2a606ad129530195329064047ce70e1666635991cc6a321b82637b315fa0fe8a2166aa6d60660a3b1ccc83501191fce6355327)
(k 8 14 0x1d453051ca58f8dab6198ec3b19dc80a390c850a59b866e4533b356b07d1f530be72026cb4b1f369966a3200d4c351975870598f8c84b1b8928705530a226326b922594c2852d4ccd1935b96b29002bf8f67f90de721282f483875f300109f9895357e5139e54b00713395d035b96b190144b75072260997c6e96fa1b4049c0d544b94b05007ca892ce403288c8980987fc6413331884b1f377d6b530b))
(br 80
(br 156
(k 7 10 0x42331f4b635a59d84209e1b17395b0b0666e108c8023792cdc32763a358744c93874850ed2279ac951a4131b86474491ba5b58d881ef11d6c191385cd252a043e26d606099a437272585)
(br 148
(k 6 9 0x26725ac1d133921ff90afed64ff0c67f7d331ac6f3cc0fb034c8198ffc1f6fe3af60c60fb0bec7c33210859a4dd6481f24cb55bac67b2987)
(br 172
(k 7 11 0xe2d70a0e908a4760a4760e990523b074c876059c615ac9fe3e14d6c9d298b60a149c93fc3aad94d323fd7b0a6fe2bc1c6bccb949c940ea3fd991d053ae2f8f902160efa34b599822cc814ec693920442692042dd61c8702866533700ab62934b8843998e97a219087b055b0b21da5d4059a5fc01fe7f9e5149a5ec7d63394d)
(k 7 10 0x3ea1c1b21f841b00b18e81d1355f60f90f60fb0bf284e1cc396836450cd0a7113bf253943e8058cde3a5b3a4fe5c9a5ec0c7521cb6361886f0b757d016ea711d808331d428a4d2060f953076d6330751ff83affe62f9a4e407c82a680b565a4142fb49c83a762ca042934a68526905758743))))
(k 7 13 0x3bdac028e41f2a2d34a0142c520e1d00b05070e93e4134752c05a680e86721ae943aa68e80127f9349d4b7bf3e50f63db5c284707dc5ac6b7b69106336b12d44a66400a2751856b00ed61f41c7c01f24b6bc951290062da5c18391ac52e20f9516906b0b7d3140e29513353064bf8f8cdac35a98c786a20ff92ef0ffdcad6f618d44037b00fb7b1ae0dfc534d1d19)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch426 : ClosedState 0 238 (0x42000d000000000000000000000000000, 0x10111dfe10000000000000000000000000000) :=
(br 147
(br 134
(k 8 11 0x37e8784587f0e281f9170cd2a4586629634f358184b13f4410fcb98531607e41307dab8952f8eb4e9e618783fd13631900bf41c3c7c5731ac815c1c7c3c17f3ac85805908cdcf5d7418f7d7cea05cf2639f0797c7c73a9c5c6e2577d727384c3fbe21269c078343af87e2b9396c751e4c7ee5c9d5fce70991f2378301fd1bfd1f6771bfae7371f070f0b0b303859087e6b02c8b3d07290c50f07950794b0733d705)
(br 154
(k 8 12 0x1bc0a378179c0b148d80a198b22cba1487dbc1f14828de0396c1432ef91fc86b2d81c2c07291bcba3a118171601c2c3a4229375ca1d18c1c7dbfe11dbcba2d828fe41fe208cc0b8b02ca4318674f5a37014c6be3e0eb5c5b20cde5d070b1160e3f2a0fd11632119061f95d01e9e3cd38dfa493cc0c07d38bb068ede08ff6bdd018ba415b084924701838297863208a57c0c74e423aea18de40219ba8c6be3e0869c0e5d0ec423e169cccf5c02e485d1b158a72127731ac6a90a543f4ec64189263a78b0b4b)
(br 159
(k 8 12 0x4a8333d014c6da4a8cc5f2be108cc4608cbd04209161e7a22cc67a592f99949f855330de42232080619293d750cc0b6cca433213d01c4e188ecaeb833d101e75a7b313e01cf078d107330de3aea7a688065403029742116b18362e95852c632be3e3a87683878ffb2a1787683f43e579c1741fe2b03ecc6323a83dbc1598ecd2e9c2b0a7708395ae90678958285d07fb188b630d96ef72b4b5f0ccb2f10acba191b40733055f130b)
(k 7 9 0x1d43e20d4ede4b0b1d4ad598f81d07f80a5e2ba58590831999187ca7029361f6b0136f2583ab858576f1bd2457031bd8c1d014d67a35814ae3e32520c8e6ba6f0a42f0b050ac33321bc742f0b8903e13a6ff070b4b5721e1))))
(br 137
(br 156
(k 6 9 0x3587e5e8a37c7e5eb24a85e170113d7c11336de5eb23a1988b2aa30638921d1d645c8c5927b644ac48df6b659b255242f21850eccaa30071717c283a772a0fcbc171d21d7)
(br 100
(k 6 9 0x1585f2f13dd40cf2326fcc62e32884641091c5c01c7e7a521d4b356229f978ea429e178462e79a305)
(k 8 13 0x21958507247170842e6fae4288c1913d46de3a156ea5207654530a0c85c294a884df5ece0c10ba86f01f20a6317d71ac4b0ac14de3792c5e5614790b82ec60be14450df5ca52c5923ec2fd7897c27656144631948b8288518f5e5427e94cc6524292a3a42df064a884460593d165af2414a436cdc0c576f324c6db17d70a4d6378560a64837b663179585bf070844606482a79ab594c38b227af8279f9eba89e05d1c9eb227ba97c8c2ca3896085d5bd3c7424884dc10a28922e8e0ac73174b17c2e0a1be496176f4f8533)))
(br 107
(k 7 12 0xb4f0040b80a7892096924f1f4505c76119380d1bc8525708d0c2b47ca48924918280b2b0ec1e2b4302e1329190cc368f88cf5293505233b90a7242c153c278f847460590aeaf8132908431a194af8a50755f2117c263ee6163798ca4190a58c8c5ce4076423a2314a2a8c291311564148d105f76d00a5266be0c89c2f83f414f71641fa2e114810f29130b47)
(br 102
(br 156
(k 6 9 0x5d38170b010e29ebe01d0c0703c5e9c368e005e40d858370a8e118861e495f950370702e9c0b017907e5e35cbc174e058da38731d18c2d7c844b09c5e05b5e9c0b1b4765)
(k 8 12 0x63ae0865614d70c4be42163592b0a0c4beee10968583123b78e83185f0b7705171c89ea31c91617476f9d8306d1d2117c27859522c472705c0b2a16230460280c591b0b471943902a180c0b4b5fbf03b1d21079ab85952548c0157c05310151c842e9c1c05e3627958502d794312a9e792551dbc74393c8261c91c5d0c5193cc4f206cbc4e8ede51863035f22c4e1b473c82858a318cf32a0e461e05e06be791c8792700bdd73118b8775f0ee068e792f43084472f978be2e51842a3a7790541))
(br 157
(k 7 10 0x293c97c21949c839741da7892be1d9162e723e148f25f2f410428202c845d278974682f2084ae1623084ae3e2e90c32174139270829e2a45c03e4bc76258b81603904f5d53cc41705c9f43a305d3c1d93f4e62305d8d757c10ba81f9170ec83464f85c6307dbced3c0386307e13b0844610b79782163175d791d)
(br 162
(br 82
(k 7 14 0x1bc12c1d1635c1ff687a7b79781f9315b77e6f458b80e0fc866deea6204c569e5d0b29f0841f25e133aa197275730369e13c9fa5d05cea860e1745dcc3f20cf6cdb04256ba01f2563743072e5cefc172e4ea9ec65c8be2d7c4305c332d13e1743070fc805cdea50c333981f6cbb7e2185d8c2fc1d0e2c270ed0fa30ed0f834f19a0f81452f1e79e63176f47)
(k 7 11 0x266e099ae1f491739082b20b8be14c42cb5c8a02ccfa4bc14a14bfc414838ccd442839746b978e772662e014bd051c7322cc60e13c7c2e0f904172424a147c2b8294dc9161903707a93ba184107c86641a90503373435d2f5f))
(k 6 9 0x209b90a37dcd0574852153cc41719a3e0a0dc322e2499c153d7c14a2c4c31949d807209755fe1fc8710c9b94e923e2e7217e861ab78390aba174cd432f4147)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch440 : ClosedState 0 238 (0x42010c000000000000000000000000000, 0x10111dfe11000000000000000000000000000) :=
(br 137
(br 114
(k 6 7 0xdcea677a2b918356b07e493d231566700df5d4cd0430c145c3315a0aea062500c757d1929)
(k 8 13 0x198ecd7850476f2b8573303e1291a41cd7a24273bd70de14d70be14c313b4f080a89198ec249c9761514841d021375d0c5ae0a0e0cfcc5d3b1748c032148418c2b5d1c14bc413488a460090a3bd79508302cb358e7321d838f8d2d72139170c43b0fccd64951087e66be14ba80e0938e0aeb679d845cf114be0a66009c8599b3eba8f8d6358f8d72a3988ad65e290171b93b98a486153c2e8466b10a080802ae91905643b1c8f837570f6724205ce4235d3bd7a3))
(br 142
(k 7 12 0x7d1769c07951ae0e57370ae6e17818248e978020eba390024e3b179086e570194a28560303b10958384a058560f47232f5d0470723109ca186b002471bbf9386a6b695705a660b4cca77a3a072860e3ab189402c6afe4eae8218df4179a5b4690b4bccc2d18f0c6f1d75030d37e6f129b94832473543a21d2a08d6ae29234d)
(br 147
(k 7 10 0x6900a01b79795ca784410320310808f92a35ab86643ae0b5de053308437814cc0cbcae529e17441050708c1f41391c605470ec0a420cc140cbc5c1699831ba99de88c6d0fcccd6821d43e666b1d54e5f3f290744e6b694d)
(br 152
(k 7 10 0x1464f04f070510c5ebbce1b89eae114bc144f9b83d749de4269471206268bd7421ae883460ebe023072f4f0bc208382d184134b580317659a47534c4c9659a41342c4d235705e14133a85d041c1080845016714621229b8d8014d1ca6e4202d0443461e05a16ae8528c3e21414f2739)
(k 7 11 0x2686e0b136b2453542a3837a302cd29a1b90a0e2e720b833291e2229a9785e14828e2085e1614905642f85135a4c44d1137a290b4e607330de5f0a8e2245e5a07fe667f7303af819ba9a5341681efc13ccd4dbcbcc4740c0d2069a62065342e7215c0f0caebc841451080341014845c1bca9343d1b908c9c938034d00d7c17aebc8034d311d01)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch446 : ClosedState 0 238 (0x42000c100000000000000000000000000, 0x10111dff11000000000000000000000000000) :=
(br 148
(br 138
(k 7 11 0xcb13cf426009f426bbe1a897a019480423d70073e1448cf63601be9f83373118665129c35515cd52b9a88201b4bf8b1733b9450c1fda5dc07e9349e77b191dec47ae09aeed24180c0ae377bd87a465701271abc6374fe0aef3d0ef967db8c7f3df795cdc7b105fc6957036b)
(k 8 13 0x7b3306736aa23938531a8f8ccf626da505ac2994804863d988e8d635a78aa8e0cdac3fd6a869337f7d004aa2988cb1337de10e16e866fefa7e74b0c417f270ffc6376b05104a20cdf4fc016b9387f43144c47442b970c3a2081f22097e724ee19905fc6b9aa15edac0cbc3e8049c1b8be063e01a882997859a4cc4f1a40c27179a4dcd5ad5c1dc032f51c31f4fc279a90c01a89d40423d72717c0225046d5ed7d1a4d71314564dc7b18634ea9a94ddc0dac3714c6b7a1b80d0c3701808fa37c9fe5903311d4d))
(br 168
(br 102
(k 6 12 0x771abd9ac7538871e92f007a49f4e4635e01cc428ebb64dcaf39352bcd6e2ee16238caa211cd4a662109946eea15e5a0b10bb9cb482f3ba68862f275dd44777b23)
(br 72
(k 8 14 0xbf0f6725a0524a622152442655518aa9375116266fa428a3513e85837513e9493e52cb11628fb0a216b11483e4512d1ffa18e9c90519d0a20f925f485ab962661f47cc901f24b7d0b1d2353a46a0f925e4b594a98f60fb521983e42c03e494475185e92147d33b12f12b3a0c42caf5e1aca5c46bca992cb293577142711f214bc391d554a23a87df4cc1469fb7b988e494649481fd01fa3fc9a35116263750cca462fa163253a7202c1fdc9351643e6617ca21647856b41)
(k 8 11 0x14c51771ed04e4234d07d5c411c866412f268867701657b4bba68460183e40586f0bd35211bb97a8e18234d00c42722c48c034d3bc41dd1467b3272a2268c621019c82175118fe665efa7e134212f550e666194bdd5f452a09dcae08d0b56a36b837e9352f510a24371cc8a2a6288d3327f2bbb9ba3f819323dbf92802a282724e3b862820d26e6a3499ab82353061a8b4b88f551237708d0534250ee4127db38ee413d0a47f413b819c8ca4711c251fff18be7d670cc7f3dc290a82770306a82230a61685144d7a43577372f6b)))
(br 152
(br 138
(k 7 11 0x26918e70be49dec4d358162e0e3897e17490a514711ec522345e39900985f49fd620e0a7a4ff3201707c858388c7fe86659e20f3c46a0f94f01eea4e88c6a4ecb08caf5e8a0ebe275b4a881354a7fc2307d87a18071f2640f4e0f17771d4693e9f80ffdecd2fe38cc939ac0f999ac3ad480fb1f41fc6a9130b0741)
(k 7 11 0x429e21447461588d3cc4b132be8a2311f4cc7d7557032d497a887d0b0bcd4c47d27ba89e2785b883751265ec8d6c5f38996624f18a17d4a897c6931370cc46fa9a08a6617c2aa8d2395625e660bd35c50abe3b9043f3948fb1ed637e2297c1f3de2b134f641b72f3103))
(br 164
(k 7 11 0x2145b0fe772f6b710bccc0c4d0a60e4d1a41707fe0f92f6b0303a2334a6ad98826f989a561ffcc56d6063ccdce25311ada3823388568e9a0b7774d03b88c44fb2c1cb12f2b03511526e6586e2e269040e02105fcee06d6059a446b60d60b070a47fe0f901303edda4607496306799230ea160f62578024ecb3a8c34900c04491369775139)
(br 84
(k 6 13 0x2d98866fa16cc4337d05137239f6a42889a7b3135388cc478503f357d8a2289b8b1337d3847de3472b0c41881a3866fa1526e114bf26206a2a6239f4a95123)
(k 8 10 0x3a85cc48e7d01e6e7d0637d072d8b9c8075701e622a4dc06a202dd466fbca96198520e71807c94839c846695b03e0b071a56c69271f4391bb4b5aba98313aab8a271016faea2883fcf9a75ecc423bd86fd51235b03495a8b884e90beba89d1d074b603693106fd7d0dfaa2469a05f9427358181f91bf49a575106af6230922603f426fa170b1ae35ed084173617695b3242e788d42e0f9073977))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch456 : ClosedState 0 238 (0x42000c000000000000000000000000000, 0x10111dff11100000000000000000000000000) :=
(br 100
(br 152
(br 129
(k 7 11 0x6b059aa14a52691807297108c218d859eebc22bd9c485551525d0f02c146d715108a362487e8af671391303c23719343dc481988b2552f86d5b06c1cc4143582f241f22bd9c8b831351edb41082c281bdf0fd9cdb1255918b231712f02f3fdac954a201564a2e2009b8b702b681671230f0da3e33924d4491342ece020592c27fbb4d445130f3927)
(br 159
(k 7 11 0x1341f4288a590f9a948855508a3e72154d43929d1130330515aa8b64d310f7a21ac7f24e45c3d0cd6468998f8da312c862e70f0b7d0da73d59ece2f2114d4710b08e14c433114ce493542aa978325baa437e32e822b39782bc85637086155405908130b1aa68359f2dd14023e724e198f41e6d0660e18ccd5431149ebe8b6159c41c219c938c627552175)
(br 114
(k 7 10 0x119d542b38af8aa0accc1d03b8af8b71a41f2be0d7b5642f45310300fed19d154462125565e695f373c4499f0924e1e2a45c04af0b84c4e8a721b9b4662a97c5c0b0f964335fed7d)
(k 8 12 0x1c939d41cd2828f2671cd74bc5701c1435099d4e4a4108280dd4af8c4f25e004bc5b814bd440167c036707978071f97b8afae8ea0046e4e4272860c96ca92d8c60e338862414038665e0a3a8c6240c7b9d40c924535532072900be24503f4a94b21112f6538980749a91f391706512031e552b60d89d5cbd4e9b4661af8c373a81c4be81ba14e25fe61ac1e741bcf83c8a59895d65))))
(br 156
(br 72
(k 7 11 0xe60057caa7d18c7610cde242aa298c140339171f08e0a0ef2405b58e2024fd0ec07f9e4147d2b734f071015f00d1c26d021f92b05fa0aa2865e006ac17a2ac43ee642388514519ce77d59370531da89a8fae61eca01e8e390300abf0e1c5e47202009650aaa27d366e219c8433b1aac6261e0551a3)
(br 80
(k 7 13 0x467553856e057d0e405c864e720205ce61c229c88a9234a146cceaa0b9943311a6be87e43e876aa5e3ea682e4383fc5672960e61c17af8e5ac1732be84e69057123337e14bd540c553e8e9123598657ea85a6816421c6dc0a6f8e237e5892f5b)
(k 8 12 0x5c7484a303b56e5218900ca2288ea6835c4e184d534b1345ea217ad84d17e18432f51ef05074b64d154b61354c19428ecbdaefc4d30cb6512f05c90720ab12390fc8c37ac48e8b8f85f907e435be8e2190127e8011d2df98cec94f004ed1df2266182a8a19785519df4745f2a9f56cab1a4af273535a8a68790107554996a9340b2f51a32303e698709a02329a8a3464e3281bbea9a68bdac4d5b57)))
(br 164
(k 8 11 0x18a688e0a349c8e60635f752b0705e17f78285ee60acbc4e0ed60628c372fe1065340a2f8c40c6902151d49b939c8088e6188e0e0a0c8182f83f480182afbf84362730e00e212f09c5907a3050148e9a318ef773f8eeb12f051d42f2b004b20a0e06004010fc8388c7f03e5620a72a23581ba305107d113014722e268845a4e166907973f31d2e76e890c4a2a93b9e414bc11ca3478a239c605a379235b)
(k 7 11 0x7370908a47d073c321050e642071230c4e5a279180211bef0818e4df82387e49cd6e60630c9fa3cb98012738c6e036bc9052f16e17884049c21006da3529870bc35299486ecad6ae43826d61adec5c0101f90093a1dcc84289fa1c576b29391862714415dc2adf8a2830511e480966e037d536b0fed613fc26024eae238c3a71d554ed137d634d))))
(br 96
(br 156
(k 8 14 0xf273ba301df13c077301d0f463e038254f1468c1b83d45949ca387350a31f0f1f45145078a351592244d190117c81bb5a6a8d7c21caa1f92d8aa4a00a541d3c03aa9124a5091d62a346288aa51a1144648e9a6a460fa54a30ecfb2a21072d845953544937a30326a5ca88e4fa9ad7ae28c4c2132be87d4d17ad8067544ee44d7d35428a99b97b58da008be49635f88e628d1878d5a34a81e9a03f4bcd49c2c2d89c0b0cb5a68674386eb66a12b9859376b6569)
(br 148
(k 8 12 0x1ae0cc7c6a52348fa3e12c4d251948aa21604c969ad20fb989e26a89adb8690f915c24206e3527f83c7d3c531a9a437234d012701985978e917e92c6a5f1f4f03481a98f829eabe99835b90be35372f451ec351f0befa669e5207c298fb49bb282dd064b37e83f2fbaa2f8d4d25935cd2266e1ecd42f3e82d4c0d35ac65268843ef18846d0f69a4f3504c4526ddf2bf2b0ac04451d427365f953032987)
(br 152
(k 7 10 0x1143511d199432b48a3630d5148ca31d53c2932bef2f182939154fa76914e5346589cd68c310a40709a0e27e50b394f4b14429390e4ea9e13d1809d44d4dc1b13bab2bb81aa246c2c461b9b429332848dac1bb293c1607d3c51a323272f)
(k 8 13 0x2d0fa472305f88a27d0f02ca3233503ec3819443e82f974f88d41f20e521a51c55289bb290ee50c5c60e5b38d468d4c2693a1c8707f283e9bf49fa3e93e447135f58c1c5589d356c15a69943b158564f91954c2695b1f18561593e44fd09a56c651a99bf545dc7883df4a36494d445135c17e235e84510b35195a5ac06e8e6bae2684e1e16695b2f1acb613ea4ceaa790d2d65b3106e9a188135337a3511d45310f0872754d35c16754f7d4b))))
(br 88
(br 148
(k 7 12 0x618023a2e00474a32a0fb7a015d2780d7371b175d5595891aa4e6b4397a00939aebd553587b0e2e086a3864cb0c2187d88d49e546a8f8cc7a72b0c63333daa9ad0e6a8dc86a252721acdc25332882e3e8cd3f8c3c9b80f97d19f08023e8798d8baa87e465808e94574bc353492a439ada72c3d928357701e727d6351294d)
(k 8 13 0x173b8f2861485fc94bb9621179c0f7179430710c511478ccb6a8622eee3ca1ca28746b608b33460fa0fe563170a49e658a68c718f8e31fa7078bbb827770a6c50ce4671b9f4551888a7265f2f18722fd4b150d3405d18a93ca78383ca19b82eed0d83c3e589e4cd3c3c83816a3460a07c0b51a30f25fb0d962793310af23e9fc616f2534bc05658aa512f32c392703c1962fd1b1387a881e6738af97a18553eca88507bc97a785e03c4c5f0a449c72e8ccb16f920e6dd9f2004993551f35b4d5d))
(br 82
(k 7 10 0x17554a211cac5928988186279134061f92d19451473e8029e14dfc41bee4f0852bd4d06ff371f4377a1d88405746494ca4cf1346c3f2011149e4d31036f03c8a7d07c669e1ba6886310325)
(k 8 11 0x3fc14829cc6c2510a291b6682a883310a38d71b5d17e21b78860a8e0875d75443b2acf6423685a25332994be9f80fc936e43856b999ae35cdfede2d384bae676128b40b0fb990c0b011f455471bd775c849c5127b849a0d8e69664a8ae876c2aeea8de13e147d29c910a9e4bc61a46ca20094451009a9a5bc2292d75cc85348ba79bf14564290b0513494dcbd0ba2e430be317b4f851ec419bfdbc4a2fd4ccd35c929036b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch473 : ClosedState 0 238 (0x140002000c010000000000000000000000000, 0x105dfe10000000000000000000000000000) :=
(br 138
(br 86
(k 7 13 0x3e8fe2b524167128c520121dda92a66475b8c6c07db8c1f99f33803ec4d142951cf9bf422a7c030127f802ba03ec9f83258987e0b124166ace3fb02c5f3a914a40894a8e7c7af586cce4501a9811d4b61d4d61c01275707e1129116f45f0690a274602fac13158180fb45670262505f6eb2b07c9d6f127e8f508bfa66a475aff4131907d8082972696b)
(br 66
(k 7 11 0xd73304c0f9128025ad214ca413e9b13437393998f808b7f60411a90a42d11052955e9a7a0cdd1a5353754c7e0d9f41b3eee8010d898a6fba25094ebc1c57a6a04443e87e26860980a1ba9013368c2d26b393858810f938a6d206407ea113b6b)
(br 96
(k 6 10 0x7493968345b44e8ffe918e16520e004321bade0e6b0be919f252a6285ac0b5a4049ee49f1a2da0229a5)
(k 8 12 0x2936946f71a0c4fc8b50c011ac4c154c7d1bc1fd934d686267582fd3bfc86260a0e07f64d02838db7201829134b1359c29094265f905a50dda5691af3e016d04d435ea8c1c2c05a981dafa41f21d44edd07023ca088fed477210d2851939aee411eed282b02808d616a60a68bbd0b02dac1fa6a452b494a0d67c020eda39404442683a942c4180d4c6ec083ae5af6c8b087ea3b111a419009d8163380898a9131586b1fea1cfa98dda92153e01811ea76d60e42878ee89858433551cf81638b480d293e011b4d69f9004920f927c1101e7b95d))))
(br 148
(br 66
(k 6 9 0x2c5e6b0849c29b0c7c6b14c77758e9f903f22fc85717e4a57b0604d3e020ff7b0fd9a2101ab5a99490da42717eba387e2bcf44436cc66626011c4693543272d)
(k 8 13 0x4c6e590ae7b07d89fa265ed865f929015db7a5c94f5c476db14ae860ff49ff3d85e8e218862181f647b18083fcc54ffee8e8995fc82d14cc82d632fdd3b04c0115d0fc44300b5fac130083f2439f09652239ac3f25c8ae5bae07e404db2ba1cd818ae78ed9743aa9ae58cb9298742ecf8572ea9cd8a6c6efbdd30c2c9d84ceaa6b9c70a57a04db75d1cd72bb6d8a149761389eb87a5701632d4d))
(br 168
(br 66
(k 7 12 0x470f6119f14c0453292a47d2059e84437385acf0616ea004f43e6926d9a7d0b7135c1a9384e3f968cf83e1fcb4714a509fa6321819f83e2f35949ce669f50cce1666058bc9b15813eb4d93f4a1432058c0c37964bf26328ccd37c99dee0c27c94cf50bf494478fe5dec61388d4c284310c1f235d68b40c3d710bd1c16939ce7a2203e4ad38ee80103e76391c272d633b)
(br 114
(k 7 12 0xffcae52317bc631ffdc83f1fc97ad71ffd28460a49fa257483e42909fa25e9a90955c27e8971414ae4ff2dd08c6bea05e1b18387f91482c018bfd63e7c50710182d0c1f26282c025f9e9344520b575315c1493f44b8a35cf101e92b8b201c52fc8d735c04bf26b804ff20ea7f93d29632d)
(br 98
(k 6 8 0x10a0105e061ff83e416a640edd4ff80f142c804992fe51fe3fd264a6179c41c2f2ddd0b96d1ef78bc23fdff21ff83ecfd070363)
(k 8 12 0x5fb0a6194c2c71571c532537b10a4242a39c6a42f853ee261d67c94b217c3fe54cf9bb18a64281f277b19def657b9052af866181ca68514c0ee3ba0bc228b2997e430c1c1f2860a53e7b80ba9de5303c28535cf78bc7397e467ea18399b1fa819eadd04fd1283d48dd2f0bcff2290232fdd1ff9720727c0229c367eb18dd997b170ae2b8ff407d847e21c47fe0f9628e2afba5b47f817ebd852ae5b830a60e10c1c2b13f47fe0f96285313e56dec008a49fa0a42bd16d19a1ab8187b9919fa0a6177ad7e907284427157a9a5))))
(br 158
(br 141
(k 5 9 0x1ac52f1690da39da46d9a6a8a24952eb1b5f3adee75a28366f93ad0e14490dcf7139bd7)
(br 86
(k 7 9 0x74009ca6b4ab60099d0618ccf026b17d52642f4cfa805ba8d7bc743f7295d322fa5a9052ea0a604d61f9102eace13f4a90fc98c631b4eff59f2059c1f202061ad1f0a0ce2fd030ce1f98327cce0ff0744e098d43f9ada9757f)
(br 152
(k 4 7 0x1520c65f4241aa5d67cce3aa7c2101b5)
(br 53
(k 7 10 0x1066bb1899763adeec6036a1b9ae26019b05c6b80697ac7f0b35c02422f88107c8eb07c9d63fd6309fa3f83e6a4040e7c3f97bac0d3a942ad01030585e02d4c4c859c2f9482c0ffbde143f806760f90123c67559f49)
(k 7 11 0x1755263030d6075a36909c43fd994c3fd4d2858ce9f18cce10c7e7fd47a9aa482752999b4846d06c019f33ba85843a57100b35fa8389aa61ddc9528147934af4a0cd54199082c4c0b3538bfc3fc1f22a4dfa4d99c3f23383eed1b6067c1f217c3fe012d67d8c318086621ff4a536d9f3ac6d3545ad00433369d61ff423eb88fa4386cfa67750be7)))))
(br 133
(k 8 12 0x2a412d48e8de00b1802869a549341fc2d350c05bfc18fe33bd81f203e4f7520609804a926b783f85a6a193e9b2a46c0163031fef7802d9c1fe2604c0b014d6315c0ff1fcefba96f09afe57430eb33b784e046fa9830029a1480b4d2bb3952630177d886010860f92695d9d1f606a62ad9c57435e8ae12d489ac60246008031ff83e40f40e9a07b6088811fda3c0dfc01004130097e4bfa0a44c7f63fc3817ca47f7021b41d34018f03633b)
(k 8 14 0x71d00cfe1ec4c74238e8ff7bc3748e4f3e6901fa990d11d3f83e5bb026b075068e26a6204754a46358ca358183e481479af1c14dad946baddd093028e76268fa10dfc9c0b138ff7bc07fa2520113005f54c7d0b91801fa520e7f1f1e9d84e2190b46290089802d21247cd277d6e203fc471d314c69a315523a4d4183a4d1fef7847c53147423d29fc1fe12cc6ff52258278a4f8058d342c899f41ff66cb73e1af74fed306a60097a8ea3230cad632a68c6c5473b37))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch490 : ClosedState 0 238 (0x40002004c010000000000000000000000000, 0x10105dfe10000000000000000000000000000) :=
(br 152
(k 7 13 0xf6b8cad26e19351461e319bbcc0f1bdb80e2d052d46456da13e322b47333441f9ee48db5e00939a5c41aa380a008b86935edb50da0209c3c0783b6858170f029fd19182e1e8263f924f8e9073f85d793e1a808fe37aa41c2c9c13969fc3fa56939)
(br 168
(br 64
(k 7 11 0x330598a63233145b4db17ccf16684cae3ad1fe17e80c1f2c527e946f2de068033f52cd9e6961edd8d20b5b0cd663c0d09b142c8d84c3f1e8681a5923c4cab365f903536f22c8fc1bcd834f4aa236319)
(br 163
(k 7 12 0x2bcf5dc74993ea7aa67f07f0ba511817f8071c17fef94e010bfc5f208e49e8380b5902e970c089e853df6d05ad8fe1eeb81746059a9397a0c745140b5f1fc3f9258bcf47f7108a32a10587ae26a1b4443d710468baf0ba33f)
(br 53
(k 6 9 0x1b8620bf1334620342d9dd40d26d9a1913033366fae668f32181b3af82e338682bb5430101d5a1e8882ce22191e3f9b1959)
(k 8 12 0x6711b3195a1107c2c7d710f4850c1c54db4673d15efe161a1b9a437d7044719f14865d41999dd42e6c0f94ba33ec504442710100c421138bb8b6a50b0345915a18675a0f9b436839e8888b7519858a633369087f3f2da947ae29fb07c8c66187fea320f466b4420a5b47ae2298a6fe16033925f92b8320b5d02c9b19790a6073f2d9465a81cce0246c6efb2b44201db47ae2298b20e160f9dd0d4766d198da36a2d68d7eb3b40c8b421f88c073fb24f44400b68013f1f34b88d26d1a46c3f670f55f9a2b434719b7d0be7))))
(br 160
(k 8 13 0xae1fd782c3138d1833c91b41c313a9b65b373fcf98ea008ff4313f6d8ea3e8dc7503f30c4e23682dd47fab7de018067e5780f6c5cb24dd07033d09c7e07a53b07f762e8dd76033d6d8c87d9b10c0b002d20b07fcd80ffa9a513e26548d85a5483f9807c9681c1fe433d3cc0ff1dd0d6ce407c85eea08a16ce6e1dcdfe02c9fa05b18395ea5c98f09b2185f48175274ab8af4a01f216fe5795c3f83e42ddce42903cd42fd7472b0bc2607ae8dc2b03fc86724727c021743cfc0f0ba323)
(br 176
(br 148
(k 7 11 0x1773e5dbabb4a75d87e5c626c13c730c4e5b6e010b78cdcdd078ca5a03e9ce2130fcbe826bb6e859bbc70a43c4b2c87b765b1e04cbf26b8066c0ff0d7ed07fee859ed09e383d74219a8d20b295e8af2707f36596dd747)
(k 8 12 0x304c7a0b9a8796a472b00ecd8085a5206ea1641e69e7338ae3482fbedc5501370025900c8e7d0ff9336ee236c0c237d75016ce07fb4e11f1da817a771a3826717d0f00c3d388026b6a1aa395a185b997bdb404cf405c40d00ba99207c7a1e0e760745fde3d4bf2405bf8a41cae3cc7239461e80b88597705a7cac45059ae1ff11e7c026e0fef43dd70467f460bfc0b27334fc0b01350f5d))
(br 104
(k 7 10 0x1883e438f4a58c9a507e40cc7ff4a0f92b1c7142cdb9764b26c0cbf20192c131680613c7b777075738a321f4729f91f4721e471d49903b880b073907c88f8a3a8d2e24d8ace5dd0c35a985e3bae54ad26a058eea569711865e13a987f72a5330dcce558efbdd1c79d8e0f3d235d)
(br 96
(k 7 11 0x62b314521c85a5801c913f40b535d1d4389d7bc7fa078c4eaa6368c4037509dc6dc05879c48c1387e4db2583fc0fb1bf4e46b1d41c11cdfafe3882fa49cad0c6eb1dacb77192c4743c30ff6e5bb8c0447432719)
(br 88
(k 7 12 0x1fe35f581647350d4d696189ac64672d4729f9017461e4700b392383ed85e1e99e64a1072647d071fe88fc6f239c7d13f4710fc87da91f150c3fd9f4239f81f8a0bed2bdde2bfb4451aa7e270fe304d3e0f3d02d9fcc3f20598ee76b0e4350f43188e20ba327e99a1b3889f9dd04c8667c70441671e728c868eef95d)
(k 7 12 0x72968f1b6265df1892134b6281a063206ef4621587e405de872059587e52c1c898761e030a4e70b2b8f11cfa310591fe899f5c403751d44b7d2b01fa2f16b9d8099f7a42c22721c47fa3a9c7bc313aa981e713b017b626db617ea7257817b614804673e8583e58a561f94307))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch502 : ClosedState 0 238 (0x40002000c010000000000000000000000000, 0x10105dfe50000000000000000000000000000) :=
(br 132
(br 129
(k 7 11 0x138bcb71320dea038b694140fdb46a0b2f02cda059a82988f35b978212f058516f3e078d43e0b130051601c2e9415c426c041b3e295740207868281e5d2a4019acd80899c87a052940a01e7a5e2963073b)
(br 134
(k 6 9 0x1ae5b9485bb1948c7aeda798ef45acdbc29c401e5f920a43c1d8c1487b79d81e5789916966b83cf4148f9a4b5356bdd91607fa6f90ecbf2b7635919)
(k 8 12 0x35c6201006b4d718d9d385219eb898da7a0af4a02e20c6bcad59c28293d333883aa50bec42f03358b0e202179a42b750298819198ed8c33050b20b32076c7de2d0ec1cfc2bb6856663ba5290ac39992146a2c99abcfcaf0bcd4674b168a324bc5a3aa14857f670ce7a3b4283e459eb8815c9f6bfd0149fb4a1e97b6809aa428f885f50597a2dacd501fe67810f4b40142f24028593f6945d80dbcc9052f17ce23d8b3100ada330cc00d8fbc5ada039d9f8576d15cce94035689fa7b315ada331300d7f1c52998ad2d6d0f503633b3d290d)))
(br 138
(br 104
(k 8 13 0x1ea980af60fcf4461624e465a10cb10501736ba7aa60130fcb790c13052e938a96f219741489829fd2ee8409e8883ddd03f46f2197604fc4dae9f42ea99dda5af54451584917a90fc519e889364551939ad7423022ba28c46c4f50c75ac59c27b5023d628cfec4f41664a919cf303e69c8e649dc0f96b05fa81228226b1adba173752de02c9b6b130bae94e6b02cd61742e94a7359ecd8bab12b431ba1602fa4acaa64ba46b05fa8522c66c2f74f43301ff83e4bb36a90ba50507)
(br 129
(k 7 11 0x810b359624fd07034023bada6c14ae2b81627b12302cd60b90d4a4fd07a36552180f4a0a5701b27e8ba94455891d0c8d740864e033e4d852362d8060c14311dd0ca71e24fd0508ea46c5c2a4fc521e1c47e7c52ae8a70f2a67cce2e161528a2e08f554abb0a4fbacce53aa4cf360226de294539202e944b432708ace228789823c9016ffb2a92ddc5badbd8360fa91725)
(br 149
(k 7 11 0x2315d2cd500ff016b968a4645b6d88f96880f93f9dc6bdb0fc8380f131fc7f2b11596c1407e4adb65b52ab962572c6054a468627e043e36c9702860f8f507265ee045cdb1ae67814b2d0f4a402a042c3705fa54cf89908d79f47a525)
(k 8 13 0x5519cd2a527c0a133f6f154949903856778b40e7afe574308ede252b8552d1fe94520a0c81c5d570a4ba0a0c4dfa294045352148294aaedf360098fec3f20e6f12c08130b04c9d1cdd1f66c5883958eeb60a01f96893f4b6d4aae86420d636ba0191d0ca51620e861f917486460374b9227e831a5f30b6eeb143050c5ae409adba35e040a64b5838f8ef3f2a8d6dd779e82fce49dd520e522048e7e3d9740b14e4ee8e57b01587e724d42d6c18aeb241e95bc1b07ad44c81ea5246abd9dc0e424c81ca42101514a704c37529247a52517))))
(br 156
(br 129
(k 7 11 0x153de254588b4ffb741752d482840b7fd3fedd03f0f81172c62c20444e22faa460ff23fd214e3e603c4d4cd55280b3111d021e2e46078062e65529d823b13ca2d4a3d53fe05ee8b8283803c9db4474aae058b1059b9a85b817d5dc7e016d01f8793d88a53f0b2307d3e77009d83ff32884a50b852f)
(br 134
(k 6 11 0x992d85703a1b882bc3cf8aece2bde8799a94c773e856b370ec23b1894ae40b382fa92bf39a8073bbd0b70a3bd70f0ed7ad719)
(k 8 10 0x284118e82b630282de73431db8cd31918796a0a0181f9232b847df6b1814ad1c576a8634a799aec65e00a280a252054e05238395d0c84a526c8762588741c1f82ccd0a0eac48c359983aa58511cd51405d28163a11faac66cbe2cef0bddede42871a9998b19a6635d1cdc1b5398838852f10a5fde2a6662edc2943e8107033b00f38cc8f9bb1631ac4160c6861e8e5e4622d4bba31d489ff6e8f263a90711c478b3c9ba3351ea7ccf52fe447dd43017ba03f2ffb0ccdaeff067ea5f9a9632f02c42a55b0517)))
(br 162
(br 96
(k 5 7 0x646d94a2832470d3283ae88ca6a71b505e56194743)
(br 72
(k 7 12 0x5c15da9bb4e36fcc8fb2983cee93f475633b0c607cda95c09ac0ff9da7d2b474322cca428b8ca17a3eca33281e3117f3ef1d54c473b6f0310d9bf53746052a65f913f4344d86f240d0d93f41bf317029ac8f4aa5f9f502d8e3f2a8667bba058ce962c9b1aebf95900f92b2cda9368e238dd3d757d4305)
(k 7 13 0x388afbd0d8c2d05146170d63acbde519954c17056f06408e422951f7a1b182394a288e1aa36f28d4a0fd1546525188452528f47f22c96cb50c15fc218c87511cafbd8c2b11c662c0adfc4d93d28a161bcba4f577ef16a18c9333d54b0b160a06346034cb9228c3c6e756347d8f55b2af9f788e764d8c81566fbfcc172168c1b928b056f2f)))
(br 102
(k 7 11 0x286d48e0dc0b420b10c0a8e08ede252b11c16945c218140e37470d007b523a19523723b796a472511c14841bf982b9a9bdb86b376f1c50d942d07fa0e5705c8c3c83179ef1fe8e2311bf98851b89a980f17236f07e1e4297836db8ff5522638fcca93278edc5c9452d4a0cf219e0c362e118db4a2f0050a2e4a016ff061702c0785794305a3)
(br 96
(k 7 11 0x28ca343b10564a6f08c56874a0c837294511c3415a3ad50dfc1186465178ff70c21a8c9d86d5b10ad6e3290d463fd27c0277d5a50a63a94a288e7d430dc8e1aa37fe3034a36f28c96a41e54a528a1fd1c34210a4428e5b9e6d50c6d38962a523a305)
(br 168
(k 8 11 0x25a50d034a454a38c62ca3928b80b2c695d414bc88a2f6a14a951d0c30ea5eadd170291f332a42e940bb18b10d16171e48ff18d622e1d817629ff5fc88bb11da947fa1d9921083e4c706318b80b43791161763ba528a5fe8c5898c5c012f87aea8602d4a0e5b93a1caa6e163ba2e5d805ce158f69c21131642bd10b4d5150ed41547e528a1a8b2beb730c636eaa41ef45c6b1667fae1a118f25aa7fd7f21641d6a21dd07f22d07e6685077f43471b423633b5c68e429083f230b01f2723b1a32f)
(k 6 10 0x1fc461b88a8ec60eeec561d96847778b4ecef2b63163466aa391a194e359b8628511d1819bb2a952460783486568ede3296e192182ba717b5153e642db88e8c2a616dc322b4725))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch519 : ClosedState 0 238 (0x40002000c180000000000000000000000000, 0x105dfe10010000000000000000000000000) :=
(br 132
(k 7 12 0xb135c3d9695c9d2c35ca6444159c98a07c8e40f258d6a675620e12f95aaef4c80d264ae760c12f76e40c590640a7f62394ace5ecb9147d27281eebd4068c48aa31a9f83380fcc0319029aacd897843418485e072b00cd9ef1a7740e2f3f1d)
(br 144
(k 8 14 0x1ecd91ae08534ce0982997b284425e7e349ca3092e65ec013091817dd5297939aa1192e64f52f608884b1823ed917c974a529a899322f92119ecef0ffd334a4e1186af64eb054c0b389eeeb4fa3d2b49baf506a8e0ba52f6b05c430892ca41105d746751a5ce80aa910d1f61cb04671707c8d64ed482e0a97d21d456159783e4549580cc7e61ca18a619ea6752f941c35ae9d430d79ac112ec0f584300c09acc23215f6ba53071ac53dd23e08257a604c96b27d1c1f23593e8eba11b182b5d0224a27c6c8a8347e9017ba47c9a92f1d)
(br 156
(br 84
(k 7 10 0x1861fdcb3e42198c145c8288f745ca10bf903f5ac0e1655a8c8694072847e4782298ab6b8d66419d52715546609a9f8e9533a5ba566eba4141ec4239584e355505f2ab0381fb4a04604fca1231d)
(k 8 11 0x4503ec07fadc4e9415675ec2b2abb835b4bbd2986a530f7413139a7548ce4259a6a49d3d8d26b7708e71dd231708c6b9388d8869771ac338b83c9c8ce46ba59909509dafa4e42fcac0f9b39254d611a99d0235e0893d886b131d0c4a9f304527e82fd2fc98ea4b1dd052941b2c66d54e45c1c351d2960f1a89be9c9051ad4609f29935af07e6ba2262bec1fc8aaafb9d1333b6e7480f95f92e741403e554e4a152918b8d61d69c1))
(br 138
(k 6 10 0x2e0f95f828d2070d26fd1542b2a83e41dbc675a8561583e41c15dc6f08c14447b3b936463baa8c80e7701f277a51620e772b16332772343)
(br 150
(k 7 12 0x64a507db482352a18644cea05cea862281f60e899d4645305c100f133a8b1231743035c1e912ec4c158918471752ac5dc16644b01e8a474311c1420c1f63a32a90758cf600d87eaa506475dc5308c741f01433d202a99384653375d20a4d80fb45193fb12f)
(k 7 13 0x1111cbc0dd6a21e908fd2b917dd07faa91ac222fea3a77421a9a50fec4e92747497eec1811b5238b8b24b0457f2238ff42fddb112cf325846d40b83e51ea41c4b30c64e9112f4d90394da9b2a50385e6a8f820a028a623a18c9295c9eaee0a0e2947f9f314b62a64091d0c5510d1c641fa96c4f577052f03))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch526 : ClosedState 0 238 (0x40002000c080000000000000000000000000, 0x105dfe10110000000000000000000000000) :=
(br 116
(br 144
(br 82
(k 7 11 0xbd14220b3cc0c493a8496bcf86d1cdc43324c955979ba4757df987513eb95241c7b3952033a02c4c0f96e9ec2f14b5d1d4cad03e5b256ee8ad35473beb0dd3517807c9781fa826012486aeb0a44d16b495a10d65e35c0858267b8df376450df2368e56358819f4710c03ed3fe83299919)
(k 7 11 0x95038d672b4d28b96b349d86b530389d29d293b520313e0235b39cf2bd86b3fdc8c2d79d1fc73ca2206fef07faa695061acac5c452fc0c6106d068e6e4183553031df582123938fe0e05b595f49780efd5ad5a6a1f8445ebe064fcd66c88b48ea2b1729))
(br 154
(k 7 10 0x164ac1e128bf923b74711d6c379781c0c2f319bc31a3ed7e0e11cbc8d7406fdeeede11f548d84085dd8c4cbb9297e9d042f7d2286fc6b63770725411038f843128d7c68a71a481e4347a52339)
(k 8 12 0x1a403e9e3dbc17c8725d47f48385b4cdf82357fad6946f11ea83b0ec9f2a51d1a838926d34847df96407eb565e178318f30b781c93d28bc9431072111c06178de766961006df1e528a0e5dc8f6f1288c0f03d1c079dc784e3b39071722223dbc4aee4a844953b0721076c21d9be3ca40edddd21572a563b1d070bb6e4a0ee3cc2de0741e8e5d309197a186b8e83d1c07a3ad84707031bc4a23611aa43632949417cba4be0e10dab0223d2919c86b83018862917b19aaaf10875531d81b782f21b187639bf078f0d)))
(br 132
(br 72
(k 7 11 0x28d74a30103c34a3068861ddfa49464537974710d3f4b0350e9d8150c589c52c3b1f8e8521e1a298ec350782d1dd946d51d23a8603e8c7e7a9463503e92f03ac70303c3b4652564c86a1d2903a5e95431965e292665434cb178ec2fe4bc520a1da359000964145752fe3a5fd3b061fc03e7d4ffd25e28fa5ec52062f8d53a293b14651914fc2fe92b1d09)
(br 144
(k 7 9 0xdd0320e74fef617da40cbdcf9d4740a58dac3a760ecffd21fc77d7721240261bf37ce899eb0c8e888e9325ec64f2ee8352ff4fa818064d4bf207cf49d932057e60f9e90c7d6f30c88e57923a6888a6a0eca8762b02d1835a4807cc6b055f7f2f)
(k 8 13 0x525b4c8889943328a5dc0ee64518d5e562a7d22dfa9ea1fbcdc87efe5e0761110979f96c5b0527e5b530fc215b770767f14ec4fcb65e6ff6f08459290b2523283f4cec948281d3f2db78887e3287642b6518842143328b2520a00653762665452b23280242b6c6ee1f96c5add8bf9036a564795b050af5acc9627f762c6a45f07b287e3ab20eadb197f785e0d6237e57802310316f7e05672f0d027dabdaaee11bf01f5e08ac59c3f032fa303c034379aa8c3cfcbd2c4937ad8360301e032f635965c9)))
(br 92
(br 144
(br 86
(k 5 7 0x2f013945e4e874463ec2274462e1da31439603a6469efb329)
(br 141
(k 6 9 0xaeb5f01975bfa18e57f61364da52d21b8145c616b83fcfa18f722b1b08c80dc0b0b5d4629eb1d)
(k 8 15 0x136590eaa60d6703fae691b0a91f1b1d6ec51984d63e2f876044f34c90430289b497c0289a5bf8132738ae8eb1304c141d49c4c1ace19c4c9297522becd21727ccebec62c8020d14cd727139b005ae0698e8e7c2049c4c1aceefb0fe262f84d4ce200823173489b1936670d4fce3823171cb04fe36a843e388389612ea5849e741b06dd41b069324fd63a4a1be4b92e4ed8214bfa59ca20795fc5303766fe52d23548c5d12d8ee45c0377c4ecb2f1ae0a3fb09087c549b8960b47d2658ff020bfb02b31de428127991dd9)))
(br 152
(k 7 13 0x5bd1ac96aaa05d1c17a313aefa3a9c110ca3290b851bcbd7a4c9b13a5fcbc433285f0414b11523b3204fde3a5e219945f82ba51afc5211a18aa5ec20a664518b8a48c1755391470211a7654578fe4eee422f5b)
(k 7 11 0x375db258cde5e0305246722ecaade23610cb8274994165a7bd9252fe162d2e9bb2c954bc14613584cb543c8c749823f9052f4309f66b6b846c1324473235838f8ef63379720a5e2e6b83f9050bcb6de07211bc2aeb82b28d51782fdec6193d25e0fe41c8fe52e6414074fcbdbc3ba74bfe276fc1705e907081179903b07f93e4861c8b83826688b1f39917d523a35d)))
(br 88
(br 144
(k 8 14 0x3882c0c8193f2fce49e75233605526b5d07e961728474d2c62858cc9548a62f63f32841630a8dc492961ad2cd21d1903602bd02ce2d638d1aebbef742fb38265feb05864cd710ceba4b10cd21704d3e675f25cbed271c6d339561b33d082ce21ca4928ab43197caab0114892556b3a5840da5a841671a3d90320a728672cc20b87665ec1b4f8c621cf8fe42186f921c0b5af452a31320452a309ff1d43eb114360986fcc8619611062fce481bf31af26a437caf546435d304130ba0e8a2e1d632f47)
(k 7 12 0x340ee58c10e89b2cdfb4601d83474a305ddc66081d2ca458974720e4aad947828623947825b2d582e321867454b391711c34adc0a8e8638c560547170d28e1a03f5f00b38a91b3187d0d1979aa0e978a4c12d582c239430d629390d19))
(br 144
(br 82
(k 8 14 0x328c7ea21058420b02c42561907c8fe09607e75205ae8762b0046e5089f980ff19630a6ba1fa658ccb54e4bbec6504fccc6318672ac6fbfcc7653eb0073e00fcc6107d8d98c641241f6eb1b1ad533e04d763fb63339583e7741fd985961ffaa4ab5d3d58ccbc9d901ba9eb12d5203e553de3fd01ca9c92bec6313fea91beff31af3e6705884ac9479cf8f7611b3247af795f7e63b174866341a9f588a22da9ee922185d5483edc66f91b2b27c1b21f49fcba06f91b4f97fc9f07eb186f9c91947)
(k 8 11 0x7f7a9420e29a843ff3d943927f3f0fef507284427e2947fe0b7ab5dc94a1fcff957d87ba5eff3006d61ee06c6450da38c9a5285fcc9f5a92b1e6436481b0467945300bea0617608f5353b0143b650ce8433fe95be422ab2c6a327e1fddec917e8fe109da58ab0130b5c5c0b327d4d49c1da94eb2067c7fe8e14e94feef0ef25943fa98a74a1608e4fa183fc0679d4bf81583e467f30c81e4fab5847df7886835301707ca3fccb23e09584b2fc88e4ba914c56252183e4143d94c0c53a504717e95e08d60bf51dfc01a982f8da7cce0f907f2e5a92bf5f307e9))
(k 6 10 0x65d00c34375d8caba6111cbb92c604547bb3f08e8aaade0b28a8e4a3a4d627bb2c8caaa229640784c0f45d1194d66c328fe59296553f05))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch543 : ClosedState 0 238 (0x40102000c000400000000000000000000000, 0x105dfe10090000000000000000000000000) :=
(br 98
(k 8 11 0x2f0f15f079ebb8a60f5fddce53f9780310ed85e7a3f96f0423d7700f6c3f9e94c5e2f9a5dc1469078d3762b2c82169db044ee7ac7de032fe220ffc07f26ad61f7f53022060195ed848c71f3a82ff8fa58f101014962c417c5645f2018c4ea3a1651cca2acf6b4559ed89a8c65f98c0c0a02ac824b163803ab1ff3a5af8790315962de0d87e1a0a4c83e7e034cab200d181a9b033d630f07)
(br 133
(br 144
(k 7 10 0xd4d238cac8615e28e8de1a88a116f1b0de2262817acf34517c3ac62610813178e95a010d9aa295d485a070346313110ac26a69a098273615bc4bf3e1e6be0ea98983423ecd4ad9c6918de65a0e9a4695f5339c265f351b03)
(k 8 13 0x3786c5f13451bc02a9818680e110e87d0da18367d0d2d01b33af916d218d7c3c36a4f436968334509f89a42280f4445b30f064064380d14d416818d36221a50b4111a8de5b7ea51dc220718cb40cf66c1ecd8063cb182983fc36632d194d00c0a01db82616d9962033553430054a189e4fd16ec0310c4301df80d03632d10c53035703fdef01a3fd9d00d4dbf6c3ea6c7c319788a261e05885a40fd8c1d163a7781d3619de206865a99c060745352b))
(br 93
(br 91
(k 6 9 0x3f84842b1ef2f07fe0140c1d21ef0fe067295864254c02d634bde58ccc59866db1d4c6ba5570367dc30e85fe2ca94130e167b4ca5f2cc6cef533f2d)
(k 8 11 0x1fc58160257db43f1f0b4123aa601ea6a51f072057b3f0bfc1c0f0157c1e97c1f747885b5c0559034ca1e02afe8be8793df78de1f8289a03091ff8dd038b0255c1ec14057f030ac7f05790067a2b3907b900f071fcb00cae6f2dc035714dbc0ff4fc9b3d1e4849b03630f00c6f04a9bcc169e8258c640181d8cde5707424ac4d3d8bef20b4fc599ef741ec45901ad43f070ca0e3f3d0bf20fe46ffa9097f052f))
(br 83
(k 7 12 0x1a874592d1c83a560fe5de2d2b8781e82c7e02592d12a3d2fdb443c0423d63430f5f7d06a5f049bfc09028fe4352ff78a65b7235cd7192d0b21f8251464f52b350157c4b5b9be352f842031e96b19323f0fcf414b10153663036f36d5c3cbc3d2c4bc29958487a04af8b37f026054fbc353f853bb6d82604ab069e96859a9f281a53c35769)
(k 7 11 0x63073d04cae9618c1cae561641e5e04a6df434e3d380f2f07e1ed28a03fa0f3f00c438e0bf206122631c1e3e0b03e0bd17d5c81e09e3b49c80b0fc14bcfa2297c572f8ed6f2b81516cda4c54c3d5cb2c0124b48573b5bc0a5e2c9172cb108a7e5ad2620c65fde2c8f4b4ae1ec583c4bf2363c5365f91303091935)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch550 : ClosedState 0 238 (0x40002000c000400000000000000000000000, 0x115dfe10090000000000000000000000000) :=
(br 116
(br 144
(k 7 11 0x3688e6a6b132da058762f47331d13a1acda39b86eb59a934019a9923a267d135a40d7245afe3497e5935993b1907c5483f5320b97c3b2d81269f84d54a295229a68ed8c322fcc702a903f02d91ea6832ae078614e04c929d480ba92f0831fd8ccc805ce94cb534740b47f61ddf9e87a9a0593a3e02e26f6cd6d1f49d1b69811175)
(k 7 13 0x2c74226e08d0c8b6a078dd1c77b1876de238761d96df80f93b8b7472d6314c473b6f2f030f23ff1aa417a98640f0c376b5718cde570ec34348c8ed0c131bcc6768a1865e462ec2079f40b988ec0c0c818dd54191b8f21e8e076192dbf2b8943f23b518c158cda8de088758cdc0d0c8b70c96df8ee008ef2fc8ec17bbf0edc5c1a5ac60eb780bc35703754d))
(br 104
(br 144
(k 7 12 0xe863391c52f94391bb927bf30ca663738a5cc8396300c348779d8f5211b1f98e296028d2e2750c90bf11a9a4e41f2a605dc4170eba8f60bd4846c6722214c77fa9a8180a830bf2c672348a66b821d19)
(k 8 11 0x3eb8a18119d14e943d03f3267620a5482d09f21ffe18c96a4332562973234a982e08057700c71054b014068619570224a0e26ed8ccf9962220a265820a96189c4bb1e88dd50c454180d62572c457bf08d141d64cde08cb086a9bf42e07cbb817a91101c0f901ddc2a8f41c45bc07c9637e2d18d622a8ac1f2a62d6640eee0b4f4119ecc87a0e220a2fcef007860b367a3bc0a6a5f817c4630287918753526da554644cd8881071ff9dcb12c43fe461f80edd173e8772b8f85a7aea1dcfda66c3f0befa75072b4339))
(br 144
(br 92
(br 113
(k 6 9 0x5f0be5ac1c03f5fc4e83f49a0e249d4bf02161a2bf020b4bf72697f6d07eb20c27e5aea3fb49e99202f92696b083135f20c5e07541cbdb2664751d8be4bc9071f)
(br 133
(k 8 12 0xd9e8bf27981f6268a6c30fb0d3024d2fcbf98e6abbc170767e812b6af874530db4bfd485a205b43e0d9eaf9326c82c7afed2367bd323b8a13b7ee504c8c5c3a0281f36f3896057c14f957ece31cbdf4d91b691fc0fecf6643fc1826722f8185e059600c2ecec26199ac2798dfa269a5ac633ec5f9eccb2c34f5806a92f2fc9d118be69efa90c83a338b9bf433c185c23a901f989c08299bf45ff367617b)
(k 7 11 0x4d0bf216bf813e706e298cec1fe0c7f0326a98fe763185a697f00dedb4644d0fe5e696d05c9a463fb1447633b370a90ff52d8cf62585d1417192267df10b38cf17f3d81b17a9013ccfe0da27e6f61b4fbce7ba90dc7b204b5b4493ee3b1af8a9530dc5fc70bf022997dfdb58c0decd02a66d7b6939)))
(br 84
(br 133
(k 7 13 0xfe0d7cf741931c0c3b6096886be63865de5369076c62f867b8818337c8d105d087d7c452043ec62e69017e4672406318bee8ec01e4fa82d37fbf9ac38ca3f96876c10b40fc47f60b480579bf9ec03631fea57c3da28be1b1db18b9f8e32193e65b38183e41fdb2c5361630d5de53a91d)
(k 8 14 0x6318c5deac118ea6c311f24325ac0fd4c302d5fc9fe4e086316a3fc1fc8b60c17cbf66b13378afb25a90456910cc6f35f2fd85f1ffb581bf9984732e48ca4716bf8ca4716b19d982649fcec0b7a9a806a11082c0df236d2d706d7d1ccc015ff24da39fb69584a1a88c77921588b06a635a1c3a690bb18a6634b0ec5f91adfcf605c0e0a32b5b18cb53e66e0da3d81bf317e724d774374d5adfe0cc901f286f300f94379b683f45099554c79bd81b3fc935031fc3761c7e6b9276298a6fe198cddd35c91d19))
(br 96
(k 7 10 0x1a986d2e501413129c82539e54b2941183b0ce40bf23ea3fd8c17c8b4d20f939e5014562280f949389ccca1805d10e6e4ea0b414ea169cb4887353e86aea61b4f18099cf8805c95c9a86aea3a9c413396907c80a419b80604c7fa863e86937e89c19ca5a98690ea6953358705f219aaf953649a83960a9b4b59e217c8165a14f65a4c913583325335c319)
(k 7 11 0x1cb182e430dc7297ca0d724618b9963b649ab184938e484539634b0e58a86076f5350ec7fec62b4d4f56ed0e48389f8bbdf9cc864ba8ecd4391d7150ca90ed824d633df98f67d5cb247696a60be43f6185f22df113e5ff059652cb92989a3b99264a78a7b06e8d97e4e4874dc93519))))
(br 148
(br 96
(k 7 10 0x1a54c6a0dc6b0e6b2c8af1c1c8dc7cd214ed429a29b9a8bb69176d26b862e45e6a38b4b5cc86a0dc29a2da9ac38165c9921cdca29ae1918228fb5d2c5a1994da4651a4b587453555)
(br 88
(k 7 11 0x5a91d143b3cac4b1dd0501e2d14c866a0b8258b04751d8bcf54182f921cd6c7542d18cd7051584f1259c6050f2643507bb8ea1f47fa1ec686078050fec7c16960f82c5f22d14c5fd059aa29c83ead47c17e21652cb5f117c8165a00a7acb3f0f0eec93f08a6eb587354d)
(br 84
(k 8 12 0xbb1e8039b1849a11c1fe07767e01aa86a23a0cf205269bfc942d6047e660fc3cd2da1540c790f2d376592a828471bf1869bb2c95414690eb0b1a98f66396b330e1d0a665b13f35ef00f638f81e7a763481ff9f8e99823df816648735e38d133059aab5b33f530142d61e6430eaad4fd142b4d35c91d4876906d11bb9918c0ab23684d6d06cfa67861d3d21c066126aa8fa1298eec12da8b2658d43fda2dda3f182160a3807c8dda8284307c9ec453066d8d8417ed6e1b299bfccd068f37e054b033f2d)
(k 6 11 0x1a43051fc2c8f5fc3f45ef1140abf996113296553bcde1fa6469ef059b3903f01a1b753de30da713d050ea7a6d992d076079a5c4f724710feecb255ef4d))))
(br 152
(k 8 13 0x369c472962af2871693abb8aa028af1cbc1dc5a0b76388e20ab25501f226f19584537368cce2229c4e52e642681682bd97b68fe1d4f5843d4d7101a1e6901d322e01cfd3296553911264ee268884d11137cc229ca58051bf4444df308a0a07914e52c7143d11308e23f1817047964a684ba718c15c60041fc60788d4b7403ea78f24e45c4913277354505c044d13415641f1f87e5838c5c4486722281e86c2ea058c9c1325368454bc9dfd487b12f23)
(k 7 13 0xea07358696b10c0b0f878099c9f42d2c6494c2c5f228d2c86be299a839585e63a9aa8392193e4ee05a357534c381cc91de6b723887fed2d6a74a07fe27d8966f0e0be46a3e8bd7dac32c9f2534b1bab939430723))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch567 : ClosedState 0 238 (0x40002008c000000000000000000000000000, 0x105dfe10090400000000000000000000000) :=
(br 104
(br 133
(k 8 11 0x6a33823071c551b8aa4e04d9d7888f8b10b4670405fde94d1f09a3f8e68805c103d347ebc44f41f09b371fdf4084db09d21d09132ec0967552705a9a1d17b1cf4845327ec3d29808095308a3e746510845dc55044f465a40119cac1e8087a1e720981fcd89804f584e715e565ba710cf5f42680b367a1784496b66e1b83207c8998e04d354d2c2e1bb4804c1f3baa63a35090b)
(k 8 11 0x28a605014dfa5e0b65ede058485e2dbb82f98af5c8bc2c2d58aaa595a1b35837cdf83feaaba0afbb061795ec402fa4e93d114d31c7e3dc10e94d58978b2092aab8c3691788e4f826a320f4165e7d0f5a456d38dc69551a5da172b47e0a7d3daf00dda17254160a69353105cfa3071c1e4e09ded4a02d66b6eed23e89c372a8f5a54c254d60b9211f049c9d058642b1e9540290cb416b6eed26a024b6772b8587e015dd6dec58a19d29d5d0ce08775b69af39))
(br 96
(br 144
(k 8 12 0x1d8ce543b11ccdac190b41cd61d5b49d169dd684d60ba9823231ee4012d3b0dc3216836beeb3a223e1bb15a21d9b4042108ce8d90faaa5465a437788720e4359a2b04d4c5fa034e44d1ca9a5f48a6d20153a53750359a09a98c9b653392d0b11c5091c5b7e1c814573e3f92855a1c83fe9f2dd1053632d508568f3a1c9d41c8d8aca66e16568810b06e570c2b0db3481536b1935)
(k 7 11 0x735e3dba8551b15aacec131b8d2aaa66eac54a3b0eca553214aa1855bbad8942ce18442b5ddb416b60f876ee35555d16456258b40de7d361b6b3555194d096720ea16b6de1d469390bdb09ba7471c9b66e321a379747217b681f213ba3))
(br 92
(k 8 12 0x5e029bc4d2d135827f09211352a213111d1e1dd345eb6da23cbc3d2742cca2f1bc18cb42c25356c049b80fe6e3cc74e848986389aec24016755270f62fe8124f3a2fe3c2d09533d217503216829785c1a2ea3c3f1e82b28db1d4be37091e8f8fa26d1cbe0a04e6c2ff75189f909982dc10b4bc0fe48aa5a9a019876c4d074efde3283e774dc917f7277075d0fe4e3f0f869270fce92a1fb90e85b6082934c117e483226b059fa17e4b18c3b612c3275277f2d093b)
(br 116
(k 7 10 0xea125e1d425390166a6d2f1702c34751ace4256c0b51cbc4705a5e204b41c0c5c6118ce4071a52a5a061a248641d470c7323a86604c2472d093b053690b40ef672038fc5e6634a54772f3b21)
(k 8 12 0x16b66a6e5e84e3f83ac674d4a990ba83a0291c84cc6b1a805213f0848e3a30806631fd8dc3f98cfc14b4ecbd01389accfccc16939627ea642648473509102123a4249c33598d4fcb4ec6400ea6052f00a5e0765331d4f61e9d27743328ea3f8c8497de8310b412ea3a7b0ea3a0ea7f36f60e1eebc3d53770c4004f4be4d89ba8c54c0292c5686189243f139b3a424ccbc84058b5a546651d48469072d242a6085d4f56d2f5b8f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch574 : ClosedState 0 238 (0x40002000c000000000000000000000000000, 0x105dfe90090400000000000000000000000) :=
(br 106
(br 104
(br 73
(k 7 10 0x264612f3553213874be5430ea85d239923c1c12744324e0eacec27e5e661642c5e03c1fa164ceac9d5c10cba2e75d109f20cf2a66bc13666c27e5e266ac0f3090c1fa3f27c1039232b88e99c1c3037995714c4b2197667049c47eaa648f06c7567612f1364561c13f69)
(br 129
(k 5 9 0x10cf8bc230501df1c58223109f80a14cace402e4abc0f27710af13ae814e5822f230b)
(br 143
(k 6 10 0x17803bda945e7e669517caf00964fc050fd84338f753d0fa750fc5f228382a7ec8fe50b2948fd91c4333d3f69)
(k 8 11 0x5331c9d43323dc45f3923dd43ac78375d2160e564c919cf2a187219ce40a4634b887e2134ba806219ca3f94231c8d2e2109a5d6ac042b8f82cd22a87aa672218dc2f72878fa0e9797e9b2055e8ad23215e0f1f3f052303fc8889c7c0c93b482c051367ae50f3f330333f130b816fa270324e3900c7b1ed2e231ca64e3049da42ac8cd24e138a65ea53f330580d7d10c1ace1fcd863258690c0521cd9fe49bab3d7561))))
(br 132
(br 129
(k 5 7 0x352f658113d3902d079f8895dc40fdd8af4a07f20a008021e0e7a0be46a1f593b)
(k 8 12 0x5f321a4c694349883f314b01e75611d4d2620b40e7a0336420ee7aa52d2b80e14e966c188395d2c847501fcc3f1987e0b3e9880e57755305fee9e80fdd3f52839d8027d1f66c1983dd866b20a5e86028ec4b3912dd43aa980f072b9d8e4592ecb2fe0a86569c47502d28c66f03d520a7a59010e40cc767ede1e3195dd5841e9086f029e8a66f2cc533d053f2f0ea3b34df869531db787e198382d2988680f33174b276028d4053b6717cfa15d4c761e054365))
(br 96
(k 7 11 0x15d0bc6234808c8c23103200aee184461008d26a4f2a8a308724a190d043ac9b83d740dcd5759d942f09c1b83c9cbc8cdf0dc270f1f08c2c2709f372f87355da30ea008a62f1969047691999bb1fd321fc2f51a99383e0fd25628d7432b2174ec0a2ba50e42bce70e542e9d2c23aea939790e138780f276fa32343)
(k 7 10 0x1a3130803cfc7f20a861782f610d08e5e391712a72860bd841a07a66e097b092a728632460150cc24e85fc63f828230d0045ce41186b0928c2430460202b08c45cca0fc17de1f8380e1f84313878fcc84c87d783f0f27d523a35d11))))
(br 88
(br 144
(br 101
(k 6 10 0x3a5e0e8ecb46709fd127ec7f4b5a21e7ccecd184fcb5142193e5ca60a990e5e1660b2cc25719)
(k 8 13 0x9f7192c634fb14b457a106dc41f8d858c51e6262b3f450ae81e515d4c5e1618cb54356ce00acb3926b187dcb0260de74dc530450cf82cbb1935574302d3f3d6c83ada0d8c6fa3e264441b0998c65a48b032d2ae064c63f97ca5498eac6310e36028987b456722ea45363f30af520de28a6c7c62bb144d634306c2626b18c9a808f3218444c13f336318647f61af5898e211bbcd03f0096b189607d98c868a298a66a45f2858c531a695a5f81116761))
(k 8 12 0x19065f4318cb0810dc68a1f39db170349c65a3202196571f066079419ab433900893f49608d48792b0869c630a5942862b85a7611db1776a7d10e6f91c6633b2b8bf41b6901188861331b08ca680670c4e3f05c10156c4319cdc437d4d005011930c997730d8d0ce4268281e3b8bdbc7a889dc14dfa05c679b6f3ac31a6cd85c17cc1f87fd7ec53042d2c0b3189ac1c50229aee8618b34fa374e49ac19b19618b))
(br 85
(br 104
(k 8 12 0x2d3b8125b1d0151e1fe584c4431b8e45b0620fa710df4ce571e11f524ba52db083ef6827d6098a6bece860e8e2d20213ca1f41c12c1fa4247a05ddd6c7e1f41fda0785f077d1f04b07e95c8b484613e8de6f1c2d9b80f5b0c9c8571f3a07f427d37d212a51e9089a03c7984fd4ef415b3952674d9c82db3a29821fb3cdb08d26e17a3fb1b08bced21fcd8279a04e047b45670935)
(k 8 13 0xbd3d15881309996c612101d5303f6a46e9fcb5d20a33b0de848660bd343e9784de82b04f28532f017f9ea98ede9081a2f5b8f02433848a9071786e091d4dbddb061e51023a2d7f0909a0b60c25fc30928c2127f95b1108f2109c329bd2478bcca08a6ad87f0d10c430710d9ce50319cdd376c9d19c4d1d296692f9ca18192d3480f289f0d85f9f4dbea18d202169034233677f0194be914cb4bf7a1a46ca167350957))
(br 148
(k 7 11 0x8aa743bb009f7630248a4ff01194c2010c77615dc66d4e86fa088bcae26a2cd45db88068a72d3a18398b36c1be536c7769a0987f271ea046a4ff38c9bbb6309011b0ae9a2a87106889e9091e618b31)
(br 76
(k 6 9 0xc21956caa10994955c2689ab65a11db0012d4d04bcb1e969c434270b4f4863c02ad8fa432ac6a0a9a2a4de0501219c8af6309b5e2221618b)
(br 157
(k 7 9 0x6d821e08f62dc43949d5c272a9c47b164229809e321ab8871645917360e8488ab71e0ec249a2bb2d145b2b81ed9681f17ef89a1f458e255212736c12048368a5fd65812ab0204a2c3a268267403536c27f92749f67f2d3d11)
(k 7 11 0x57088af72048421f570138317ca45b6d1e5a45842ae3f888228b2bdc8221087d5c6093a962f94618093510c1ac24eae4796e2c7f1fc9ac2225a9fb0847110aba2c3518ed8621284e670961119d003672fecb44214c84136fcbcb63c4d108c24a0a6cec212220ce31bf0c57f65bb6218d48f310842231afcc1c52d618b3f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch591 : ClosedState 0 238 (0x302000c000400000000000000000000000, 0x4105dfe10000000000000000000000000000) :=
(br 148
(br 144
(k 6 9 0x15b14630011b63e118cacec04c566353c54d0340ff8d82b610343983ede6365f9f11d64fd5f81a06cbf2f60fb1ec4d97e46fcc4ccf01f2e11b062f60fbc503)
(br 158
(k 6 10 0x1cc53b983fc5e31c7c7e0f8f45e01b9f4f88162a8b50fed9f28e70ed209e275a8226ad47e16784b54587350ef3f07fe2d4060f9dde9084e1b5997316afe3d8b1d)
(br 151
(k 6 9 0x2afcb7632d4d06df71f89a796a030d99e253510e6a1fcb0b47b73459e8873500c7ad2abc2029e40086cf7841b2dc4d963c47f616cd8021b693d030d)
(k 8 11 0x6cb534010df093e38406d2361a748d4d231f783ff10b983e1d8b32c6a01d99689e1313c6113bf04f07fd59ed179e023d203fd7e6f37f968360d3db9819ecd9c6150187931db82ab5c516ae625e1990cc3345099b233b36597eb5353f0c6c216f083f0d96a683ab12cede2cf6ec04c065a9a1e40c039f0d206368a268f227fbd976fa12cf86f841504d7e45e79e87d6f0084c845594c1fe7884decf11b039b55))))
(br 166
(br 144
(k 8 12 0x162f908c605998576a0a861630b47faf614c2c13fc3fd632d330561b43b54ff8e83e7b0ac740d5ec3a8b423f90e6a4594da4e70daf853331d0b03a0e532117f3a3dad47446a4e73d84547d9a8b22993fc2122da8e8225fa9b485629f082a5315bf8bf5e406c94c61298fbc7fa7385ac60a439caf62a7386cc6870f22fdb51e6fd4c0c17e4862cd3e5ac63fd0b473e717a5ac60a1a40b35732b057ca7897efc0115a3ec23ecbf2632d534d)
(br 145
(k 6 9 0x3f0d9f4251bd14670da18367b522799c2a279e97e452781ed89a1e99c9f338188784ed7599d14214f550063e33c4a63e1268637d43ed02fb434f59)
(k 8 14 0x32c44d8bf4d206aab22ca6c4f1bd7ef3675561042debf02503ab00e0443c2559d7022143185621bd340c551e90cd85f9ff4f44ddfd39553c15a0ff037b03ad4bb4f069a5bf21b09764a03fc6a568a621e81d43268885553986613d1d26b1856548acf44f26aa9087b62fa1cc35072fc0347d8b20a5a9a26d1f618c1c74536900aa6630f1cdeaab1658cf66da996f080203266ec03db014ac314f99d551431cd9cfb6739dac6b22b4379)))
(br 178
(br 158
(k 6 8 0x13c30da96b5a8a0c75ae606ab8fe452795a1a4a065394e3d7d3c8456715ce6063d0d0b0eede2504c30f483e41e86b1882f2e65721)
(br 146
(k 6 9 0x15c4bea00d582607e57e1e0553e10057612ed8262555450b20ff1b65933e71658d0c2d0220a73169e817b63182fb05590d)
(br 150
(k 6 8 0x398942bfa83fce12d5179c5715c9fa07fa98a94558c58452799a1d8c13094f13da909fa319f863033d9b0d)
(k 8 12 0xfa18cf4345f18df41b3e88b3da96d8688bb126aca1821269883654a198df46da6b857c0882cf4db10f086b7806c0f634fdb114634f555f0be862fd54bf133fd8b59be70863e9b1b0414f556359014de27e81d7316b1857a9a506c31f7d480a6f13f41fdb1cd9e80b19af87f66cb17eb43b43fb63ef3987e5a7ab20b4fdb2198f43c1116b4ed868180d0305fc2588440f0d81869e82cc3c0c376c4518d3d5417eac41b2193c4bf4fc36870d035925))))
(br 160
(br 162
(k 7 10 0x674d93d644f6108a6367b393c4f1b5f08767e72fc29b3aff66c05fabfd67cf0ce76b9ea49fa01f3daf15497e40ff48f92fc83ec6c24332683c07f6847c83fb47fd9b59134e74d97e4e70d93f4bf209341fece5f83c07fa6d4988f1439a46c051e9cfb61e078cc5693f47423ecfc7ac6768ffbe3360d87fd3d3b5d79606cc41b7897e57cade7590d)
(k 8 13 0x1a8a842a60a94c7420989f4be528683fc2b81e747b0be16fe13e5cb4a1d1528406848594a42a7526d8620d054ea68ec0e8a94c5309b45a51507f8119d0420ba501f231a6f7474549d1141a0ff2198d4ea4036a444ed847d0c44d090243167ad45067091d0341fe048d20f0e86d48fa9a16012268ff1f41a0ff04d3467034c4a77d04c3ea484ac2ab393c229587807a295928360d9e89eaabe088aa2b210f44f55637d39))
(br 184
(br 162
(k 8 14 0x1e41c0d3c96cd9f80d9b17c4a1986d4d2819a193c0d99c1f529b0def07e1ff4d968be3dbc81e0ff9e3361a0e7a128a6f2079a45a1a1295c152d5fdb05ac233a7de44f2506c9e3485a073d675f551ce1e0797c0d86abfcff607d7c690f8f437c421f687d3621b9c34cc16a6aa83f5f19d553d645997f556f50f222db0518c47dbc822077bef0bc0e7618c7a5a7b1526c3606c26f656ed93f406e95efcc5f34b185a23ecd45569795309)
(k 7 10 0x13a91d815f62b3b52b1250a9430d03caa4a721ec54a62b8ae0ff11443534a3b13c1e7219f64fd27473d2ad18d4ec58406866b286034097beb1bf633fba28981df098c247b31838e109530f37b06f084fd29b1b380801446a4f467708156453db0f79))
(br 190
(br 158
(k 6 10 0x1fe2ba1cd4092b80ef383f406b983fc0fe5cc826b5a060484a0067c240c0395de443978d425168407e8df451e97908d25383f4570f5cc1fe639a2b3532f0c40109350b)
(k 8 13 0x2a40f637d0684d0b58ac8630101a4101a90936c2bec540b5201c16c4940d09eaa4a72229c2b20fa9bbb1041a4d67631041bc20213f41f90fc7ac61e165560afaf382ac6048ec340918d654d0de40d1540d3d7910c1a4d8346d645d955e40d14c76b21d94f567b3954c1af24fd731b6f20d03486b2ae10d64596d868288a2c8b2866da2f39b6591b02ab24f36d15ecdb2c8692879f30a8b57911f62696aff54c9f2c96a1fed586641f51356aa7ce136b2620cebfd01cf0540122f9bc96a1febbc0a15257b0863fd0ce8fb5313c67f1050d0903))
(k 7 13 0xc033cb18c60190d4d5d1607906a3ed5f6770700cf23f90500eafb4e8e107051c9280d0301de4569695d840109fa4531898e40028a13c2167ac55450503c5d8253fee1016379079a1630bc26423c824090b1081a368d426b514ac70915e44f59166ad2b2cd640f009e868c337f94a1d8381b864fd0f12fc9cef20a2b3a4edcc3a41c149459008033ec61206820f9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch609 : ClosedState 0 238 (0x302000c000000000000000000000000000, 0x4105dfe10000400000000000000000000000) :=
(br 100
(br 144
(br 146
(k 6 10 0x18628a22aec2631914ace7039f0568a018cee72b9f17e831032f44efc0a8184d2c075c8daa10f8f44b37f8bec7d05facf5217e0622b18ff47b1508416508bf4ae7c113b01)
(br 162
(k 7 11 0x1ae313a4d718e8df8f609eb8da19a053f6d1e70429fb679f15263d71885ecf0a0a8c43a4f67f4f050845456ce16028ec051ec54760ff1520a108a8ec9fa0db3e54b383e4ac0767c760f9056fd8c040ab5c9f011319)
(k 7 11 0x17e8553a190de07cce8267f2ba3fe94084320ff7b03366c63a05fafe15037f8abdced4819633b3c44d630017f2fa90cef627cce4fda96f0011ad6a290a548ec05c44f8e8034a420e83ffa5114879f7f0b07c82663192b014761927c9608b7865fc09f22ade37f893e265f81b0bee75bd9dec054237e262b09f2116fa90ac9e27a5afcd7196383)))
(br 149
(br 81
(k 7 10 0x693e81601d5b3872056162fd25b387d110bfd5a27b7730062fb0ac074e15be832031b3104e1e7d55809d285908a8260be43efa1c4beac1f14a2a730b2115bbeda116fe2d110ec2d77276901)
(k 7 13 0x324c63200bc80a4b085624a13a420a858e337c283056a5bc6f19efc674b04fd12db80f0b15a903a500d665b82a0103131e40a8581afac80542c43c36e109c615324878415836f0217305129c82101795b15c71084cf5ae6228b71899c2ecc01339140be7ad0040b67714b01645d1598d26d0fb89796e00fa56e1f1b4435ae6109a4ad6d01132b))
(br 114
(k 7 11 0x158670355002de1dc1f256620144c1ddcc9fa12d6eee0a64df8182631418697719c2c6dbd7c0e34b06de016e25e31a595be8132a9643d2fce48de8b7f0df8e046dc6f832d770045600f08bb27e38b2551e96dbb18c8161581647da5b98166bcf80b734b0c828e7590795abd26c7c058c2c8184c1f01bf79)
(k 7 12 0x2c9557cab36857ae322a8f5f403fcc44a190960c7d0c95862592a8197800bcad881315505ef217989582b7d0ac02131903217808262a8f406fcdfe098f67de66c31128aa060956caa720c8c4ad3c3c8c5325639ce2fa312fd28be54928e6f2b612d62fa5f1529f01790740e627bc242167840e9e964099ec18c83213d5494e403e4c431a5be87b1d192b8b))))
(br 106
(br 104
(k 6 10 0x5f0f1f4cc690d2ec33551a564945d98804647d0689409804f4660c5f3e8b255250ce287b3d3907b35eccf4441e86ad40cab4fdec84b53d87a1ad210ad40693ca99b3f3d3361)
(k 8 12 0x7f113d01fa183999a46957a50573db3b08b233aa8196e2507a02f2318942fda6ad9c4b079a404094fea4cb1eac988184a9b0a77e7a2ba5b0868876900ccc0fe5a43d3325166d2018b35e1f9e99968875952ab8a629998067917cf24fd5f9d83a19782f0bcb40e19ab66cfc1312eb4bf4a778942790c1aa6218343fe9b2d05af60d00662010350eac313e9e4bfae0e7a0184c024f5521))
(br 82
(br 160
(k 8 12 0x663b0cc760799c33310edf50cbc15e168bc0e6cfe14ed05b02a5e320dc2613d0b45ea503690d384348ff5ec0ff41fe21a6d8419e115807f8d81998452b0fa17c206da4a99b030d0ecd26b85444bd0b4542e0c241138864059585ad2b6024fa177a9a189f45f19c83eb13092b4be4e9dda454af81b5a174a025ec734d0e6161ab60ce26122b5cc3441b3af8e75f38be82feab514a95f38989f83bc0bd8cd543ea3ed123d98956d214cf62abd0b3d21)
(br 148
(k 6 8 0x22c9b7a1f8f4841f07f361a15954851636834be556584c281e969cc349a598e6761209a7a1fd08a9b61b38b69)
(br 166
(k 7 9 0x3e83f2634d1e4fa16cb43f203de44f5f135c21f8f50df58c4325210c2421e888965909e1fd01d0cc44f0f485f42c81108627daf1eb4c5800cfcb4cc2fc29088fb16888a616888331ea990b48a6108a87fa40884cc29a582a5b064e85aa60cfcaf6e72b4d0b09)
(br 178
(k 7 11 0x1a4d8021af2184f2258ac1f93854a4327e86908590693f48634884ad35cc0c203692d0d0c25a1f8f50c841580cc21a19ad4e55586f781a793080d03432d2f0061a21bea6b18590b76c9e5e294852f690d10c43df369521a424a09a1642308881a06b882c0fe81f52b361056a90d251df527f43698b)
(k 7 10 0x13c1a0a642f20340c0a86bc8432116c35858cb43b01a062b00c3fe1792101a062b04286f2c60e0fa0d2b4d01a0601f2630d2b18c86c20b43447df090de485cc1570810a9b482a16c20f5a40d0b01ac64fbd9095c5883215e400bc93f06c65aa10ccd23b0304c850301a7b31819e404849d1ec1a2a1e49fe10868264f83530b09)))))
(br 148
(k 8 12 0xc8b3f0884f048fab85e4d15c24cc16bd87bd502fd9e96cf8f81fd6aa7ee47b26bb9085911068f611091ee2c024b4443f6b998ecbc710792f3d9fa58ac3b092a90c282d8b108421dc84f52c571f49e2f90bc9a8be9134d4ac178065a1a8b2f535643e998340d086e40de28369f132d030b45e0fe2a5a23064d090b0b25e32d645ee6658f4044180cbcc422988aa3d9b212e46adbce906fe4d9cc5831b341a740d01a0dfcb93b090018ad1f66ff599780118b5cb4446580b5ccb31774d69)
(br 76
(k 8 11 0x1d8571f4f02c710ae725b8196b48683ede858264761ae2e62d694d0ac4301af8863195be81ea7a0c2c342fc9e3060e6fcb4e65719f29d6361210442a8f4c44d7d2047abe42068bc55218503e9e2b8680d2fad8875fbd4d0628a56d295a5f5b1e908582ac089c7a42788423e9eb09e2063f8c60c3418836dc7d068c7c42fadeb81a7d05fe1899cfd7e0d35a5bc57155ea04b065a12dfce81669a521084221097a215f0b0426238be85b6f5f694dc5)
(br 70
(k 7 11 0x3322c44790497c84090061225bc97c8614213e84b217922c42be3ca0c9a0a95f69629854b4333519cfabe12161e4fa423ec58019d028f2835480d4c832b09690245e068c4be42106122243998030d04ab89e0d0f5f43d31054e6be42161f4629a1ecc484059c7b47a1e908625b8c402b2061a046a49a154c431338d8185e118309696f)
(k 7 10 0x88cc048fab87b3d2a8661897decfc8404889ec035b978b655218520c83018b23e9e1f46296420857abe2da0df5346126896db2cdb8b20616dfc2b061a6289de121f15fc07da681a338d8185e7b1fc2a2306121616c7d9b2a9098a7f4e862628d818a69d8309033a5b70b2665bf8818fe31830d106120daf9f40feddcc021a314d69)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch627 : ClosedState 0 238 (0x4202000c000000000000000000000000000, 0x4115dfe10000000000000000000000000000) :=
(br 92
(br 94
(k 8 13 0x5cd22d19082860d9f5bc265ded2cd1b19486fa3202816de3795f66907f2820782c47ce78b92d487d6f06c64458c80afb9e379f46f04c646c2c168c81cd9e88b6f07a5a07a36c62e5f1902ef60789e0f0d8bd49291840a0b7809fe2ef69e4a1a40bb1ec8d8caa81617e047ccb1bec8020318c64012a46dbfac2fc9fcc627804790317e84d6317c318c0fec6e0c7b03102a91b6f02c4f269e82fc8195403022fd037e8dd481b4d63171309)
(br 100
(k 7 11 0x8c09db0de252a42604109380a0859a3e9e4d3d0da1f132a8da2106da4f6049f6021284f219e9083d0537a684e689dc25011376e43193d8b0364e26a042c010ce012d4b3d097f07c2a9389e893d21009670fea1cda3c9dc860402dfc3d06d5f33a0a002f296121fd1feb70ba18ee796f4d73)
(br 106
(k 5 6 0x170121894068f4aa4aca008020a1e954943d438b)
(br 88
(k 7 11 0x268ca2c06c08329a8b0d25fd438f808de4b024322e0c85d840add51f26a5a3fc4c8f9345d0f94d5649e40c86c082feea8f896db4d732041f93c584f17c8639d2d2f84f9d6f05fdcd43866c0b54bfa3d4f2049e129610f533a568fa5fdd5171f15)
(k 8 13 0x2125154419ecb425bc4b12c13722a8ca963d84f28020aa652caa06ed886150084968c96a610092d636d95eeee618c964225dc9b65a2a2e04d5b09b7d7910617eabf496ce33804671b13092d6f0123e4d1b7ca0ace8be4096daf8963d6d8c6008984968c85be536dccb907f033a6d968a8b85865251164d7722c9a1359c24b5bc994598401e536dcc5c37008c201136c686fa45934e613fcc686408f43d13011b1969)))))
(br 102
(k 8 12 0x26ed8528b4342c54530a84d571ec2d35cd47d5f06cfa1e162282c256510b4c5bbb783e8942105084cad2ef1603c6f04b387725a913af6c6162a1a4b46881bae3da7d297a734d0bdb170a61526825a98558cb472a58542c241bddc7b150b8b2301cd9442162a96529341401bd82c6905a68d20b651a44d93c05b41642de0580ba50d0817b1502dcc846909e79730b6525002d21a9cdae1080b685a4090bd867350a81f90ae7b674f730b0941)
(br 107
(k 8 13 0x2e190b0c7c643037d27b00b860987e58c64a4048cac401f212a604a183190f0c06123252ae108a917a50642412d29542ba047c05c4e042c24a45412c34b143250a4544ea585c2975d089a1612009d2860093e86658024357091f4cb1b171f0e9e5434d10d866e8361321f287e44a5232460a442563a4fe25aba18be329b854858392c062ede084cb524b4a550191f0d2308410eed480e7f05066641482f9c6a5508429030c906065bfa418647f7d21627020f9a229033284e4210c9fe1319570941)
(br 137
(br 100
(k 7 11 0x2243387f40fd55b9998fad7344f70dc9f366735ab3d2ac297d08f5c7c7b0f89e4d3d210ab109e812f5eb9f4423e5223024fa33d5884cc1c3308c9b3399d5881559562f9330fbe8f7ae05c1236013814509676919c4f3382504bd9a406a457770969e67372127)
(k 8 12 0x210670406c647d5c10bd815170c99c288b6f36c5c39a2df40914fcac38b1b196900dbd8cc662ec4129bd5c533bc587b61ab987163207e66217b374b3325ecfc33c3039e8a9484b09449b6268a68413d2c2516214dc5c525ac60811f2702a7e665a6b99e840967c33ea82b3e7e6605c369fd71fad455881f9489b0d9fc5bd8ab1b3e99805c9ffae360033e37094585e6c0904ff1b177d1f03f24b04c011be54d1923))
(br 147
(br 67
(k 7 11 0x5c3237864a43b8b80b63329c4a5626786c861484852699b198b0ccbd198842c6105e6c07e84948a86669db0150b17e8616f184dbc31702d2d8d620b90c7b0f9ff40b92eb48b3da704b63788fe589e04ff1f63435f1923)
(k 8 12 0x2b8582e45bb812db19695888b22c5c574b6309a8ba726c4d2b8f9b8c8438bb1230143d11a950c4a4f8022fd10c642e1226c64e501a19ba21f29ce06122547c94adb39c6e710907e801a1894f6c40b0420332cff384d1932d38a91f109b8427a04885c52d042302a16231705415048b83f903f5bca40142ea412db0ca548b92852174305c242505d0ddf23f9002da3a424a9a50b07ea084a4580b413d11a1d88570b5884d5704d575e85b1ac48c0cba21ff00e7ccc39cf80671016d1347f2a47173bcf48488c7a03e47fa9a50b414b07))
(br 152
(br 77
(k 7 11 0x2a454db2d1703fb6321095ddd62163d2098dab54a1a218542415a8baf0a34ab8f80f05a25635316461b84202108980dd7294123d219f14a5286aac3e81691b0cc016d0f4841988d147bae9e0369403228fa2c42650f41)
(k 7 11 0x10fc46e1492c1f8fec5c4cb10f4840422fb9af4e10898d7ad539624b3f0d0163dd7368961ea09080cf8663d02e4b1fd9f8230a94ec94e05fb526fae360bf46a087c42fd29589bc538a97bb62e19b5c3d21034e22b6d413dc420686cb163d74b4f02e16b1021328a9e8aca41b9160d130b25b6ca91144cac8b0a46cf50418c5c7c0b0865fda129230f))
(k 8 12 0x6485b6108a8b1c12c432d3160c832d2b15722c2fd0148634b792fac09096130a2189ade4b570862f168ab10853486c0a2c574d05fd56c095c7c648c19cadbc5fd8424ff0169a8b10d4a186f4d790144501a18b8154b028d1453341e2610d68067a861a4d89b07e7740fb231376c4c8f93442963221842264f007ca1a7cd9566d6b8e709d68f4867c4b1583421136735c71691b0941)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch641 : ClosedState 0 238 (0x202000c000000000000000000000000000, 0x4515dfe10000000000000000000000000000) :=
(br 134
(br 144
(br 100
(k 7 11 0x4f1ae960321a6896253780c1300c7f61d87615034f26f483e4990323a3b12c0e043b0ea7876194d6312c25096fc3b4ea5b3f403e40c864e8ec2a97d3521783fb07e8a94b990151da5b384e872acf8434b7d8113a22032a9f535e414a984e2a1957)
(br 94
(k 7 10 0x1f25e18613c50d18aa90d2a58b063622044358abf250cc1a0b4bc2b06618cd0608854371483197d015b303c182f6f0ca0d7e3e0c8bc2a66aa4c864035307cda1d1106a1606c0a6a06c157c7c544310c0a4a18e0c64036f2f87)
(k 8 11 0xa9540aee80d15030d70586a5bf8882221cbc9d10efe16035fe14611e5375c44b5bc691a5550e609fc608a836fe166904d27f9064d13c909fe2589bf89e4dc5d711190a6e6185540683e40cbc00d849afe223054c9d0349aa63b730cc830cc7fa7f909fae4191fec2a63b2f18483268c24d87dbf8fe1db0bc88a58612f0881ae6320c8990949fe660c86935cc33bf9cc4dd711c51d)))
(br 147
(br 148
(k 7 13 0x32ce23082e874e78b14156322c65a790cbc2a7e9607e184fe6ca414cdc1d9805111f03fe5782a1736660aa09e99653a0cf412d3a0f14061cf1f0ffd98dce20a91622308e9e93fc20938612f1d0d30f8e3d0cb332697854fd8eec1b01d632f0a8ff4154106eaf0e3085517062ba6ac81bb482e520a418a68b27f9becb14b1dd82a37055646c57c555)
(k 7 12 0x13d4f662e770b0cc4f0b410224bc51dc5b0b148b81667f364b0f25a775b170b2ecaa046dd8a0881c5cf4a4541408ae4ee160587c7a520f58ce61645fa0a8b89a154b0716eb2ae82860542c0a818af525bb052c15348bbb98a4ea580661111d0c21e828895ec4068895c172c95454a42d87fa7f900d52572ddba74735ec48793b978a45b0b154125))
(br 150
(k 7 11 0x155a5dc01c394802c741d26bbb7ad80766c7c66deab160581185022ddd9c156c2c5c872a948a855b7075bc2dc34442a962feec6f5b2c4a9774b0f251169e5919637598703e4d1326c9b13595519)
(k 8 13 0xf25bacb7a08416f00ac5a58881ab5d05bd6c33b7aaaf80a12c442dd05cdaeb6de1a106dc20dbd496eb20175c77154b0cd62459482a214155250825ec1106ec1559059e32f608e8a702cf57636183ae0a4d034552c44653c55033834f2b6162e05d54a45415d661d0c035056c5716cae82aade1484e8220d2aec13edd056c9f55251644a0d21f631b15c43f715c6d661c8704d640a58e6c29691b551937))))
(br 116
(br 144
(br 148
(k 7 12 0x5705c068207f65665f080a999053d96208662b020a4b5340c74609344104efc9a2e6bc18d82696f581acdc30b4571f10c03024d13031107cd24107b865209e4dc3136663727d9ebe0fd291d7d1ec8220c08667b29057d71b00401cfb5476364095f5e6c8335c5cd7037d1f02e03294d55)
(br 100
(k 7 13 0x17003d742348741d252d8de830baaa2807d86c02b61602fd19c1f29e1f41f29a33c3ef38067c4fc0b383e5df6a6094f63abf00781268e83e4ac1d3b0fe4e05ad86b8f9982c1c140c050a60c0bf4140c3b01fec3051711)
(br 94
(k 7 11 0x17c7a06228664d030bf033326e186601bd9367d1fad55026e29064d172d6313c0fec9f064d552d49a028a4e8544d010b0b55a3f8545edda91060d15810df060d0b42d15334f02d17ea9a6818e90616818063d90237064d6f037061d8540efc4d30cf416f7c0869bf16cce28325ea5ed5812fe647c055df02262f7b04c3dc34d1711)
(k 8 12 0x4e5b690354d5b0b1a45a548f888ad450182c991f28416118117a169a298ec0b152d1d04d5b0b15cfa550674d0b5b0ae4d7935e0c442fb2e140a8896c2c531db48196801eb03303088a822198597d480b8303413f454cc0d3d964d1d6f006760547c4402a7e3a0611330765a1da7445a42a96cb42f0560d14062044c2d2f11850663a2045e2a220b5ec054b41f6f70dc197a014d5b0b17))))
(k 8 14 0x1187d01a59bc742e5a80c09fe9b1f111040df4345508ad4060340df4a45502c2296b508229117d0de08dfa08051129034d13c11054740c018e844157d1c382708222e2a054443a069e3e0e814ae0dfe4a112a83e3d7d1504425168e83b8227803f4753dbca7037f9999f6151d4f2504415fcae06522d4068203f36a370a4188ffc9b0fcb7818e84f6c9a46c69010d2620b764a40c449b0a40d542332c0462bd01fe0b4741fac3297d4d19))
(br 144
(br 100
(k 8 11 0xaa02c32fe2a9f58f745506f7f0b7de712c3208bf8aa7d632d3347608d486b888d9f42314aa86e3b01631704c3a7d06442aa318420b07cad958733475c44990475c0408f38c617e82317e98d2cdc0085b8be8016322884299e89c3e22aaf2089ae5680938f2632b8f229b1bbef745b1cca6220f8f5571cbf10d3e0a2a45fa563c8029f05a58f37ea6088cc6d073be712c325701476f20bb19683d550a6024e5b14dba3a0f903)
(br 88
(k 8 13 0x635518e1c7117074550c53530a282e1f978c4385a715bbf01cb61d3940e5b0b4741f38aa60e9f4a105c3a1861bf35c04bf1e404571d8016162a9b19690f423e99ab6e2438797315ae7cab616962b9f40fc92dcaaa1858a1f925843c5e587116026ca18e8c8aa0b7146c65ec80801c507f85200bc8aa1b93c6c69013655fb8bd62a98a296b8d98a17011303ee50105b8a0fbcb99527962eba58aa3485c04e92f876cd1f05f9e93947f9c5534b6111)
(br 92
(k 7 12 0x18a160fa1b1f3482c5e741f4023ef2318c8c62e1fa74629d8e73a2e6b98465a441805fce6d7308c232170b2d3bd3a3f8ff2534ea5816b1ce8b93a53c5184647465ec85f811f0dce2163642c2d3d0f9a7ac29c18a6061e40efc31c18c819e9016a471790b41b196317c32040fb3dd0e16afc335a065507c04408587db24e9e8d8981d3d8b4a6065505c532d016129)
(k 7 10 0x65a45b0b02c4b0cee9ec7405a59bc693942c5c299fc536314ded2c4310caca78a3a15418d57cc5d8b321e45fa4381c3b8aa652e602d2cde0024ed2394042c640caa93201a98530319872957))))
(k 6 9 0x172b62303c0611932059183be8bf07398fa0a3e91888016bad9d22334416b6fade8235c4103550c9164b40ca4ae5a91c384b1566f5d6a007e66fa4b75c2d29031119))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch658 : ClosedState 0 238 (0x102008c000000000000000000000000000, 0x4125dfe10000000000000000000000000000) :=
(br 148
(br 144
(k 6 10 0x2f27f999c2c541026853693fc136295c57324bfd40d93fdfccc1b2b9738a01f6bfd06c9fefe82060c7ba7f112b81f19abdc82fdd3fa086362888d27d07c4d5e760c6314906c5114d)
(br 81
(k 8 13 0x4a6ff3993a332d13ade1fc839b91a675cc792d1e47200818013fcf9b212ccb11f2e45af604625043dc18f6063914d13637e5987cf604e246a8337164e8960f2fd986a3e149ac4e1488bd85a1f9cca4035897998d1131aee4397d138bd053c0460c270887ce8524b0be45a6929d7c8b06c444e1f662746fb1111f0e5620fe84e593e8bec09ac97ecc29cd3304c2f3f35844df68892590ff93a0b285e03fe22420c6da5a521f9ac131113a0882b98b4d)
(br 137
(k 7 14 0x1a62434bb55cd42f850a8061510a3e7be12903fa2eea82d1bb32143483fa1ff67bad0a361a6cc821fbd98a28720309f547b20ac53a139cbb847c8d21ff1b0060a57b4a28f20313b39b210fe9db703fc362014c692011a574e41f27c314506efc4b348d66dec350be25040e2c952760c63a148411af1f3555e215d0842a82ca0bef482290eef629214d)
(k 8 13 0x13f443127d9d38012d11d05144f350665a351e4068226197245a0a5e429397307b21328425f92085ec212f1496882290be7242e6162425e428d5ec53167e96359164d1302b2a3c948f27d6526cc8fa9f0c51426353fbb29c265384e2c7d078d52a2e98e9f8401d387901a089a78737905e528be905d7345a58d41317a09fa28828b4d2b26c07b2937b48b26882349ae2c8b4d0ff9a8062903e2c71bb4cd940371bb5344c030cc16dba0b28413f8b2ccb933290da528b4d4508a06151ec7d0d87f69aa15999559))))
(br 160
(br 147
(k 7 11 0x1053420db821af8304c5214a19069e1e2a20ac40ff83ca40f4327869af4d391542929416427a0aca9882bed07adb0b5634a420844cdb49318aca78403ff8a3f058e873625b8e45652860e69c59e71657d3c41828420b2b0933)
(br 91
(k 6 9 0x2ca383a17f94edabe1e1651cac25008aa9224a38d610adaf9c9da9500c7a522da68524109059a2a7e45fe2cd1554021140aed531b2131)
(br 84
(k 7 12 0x29470a57c56da0a456122281c06210a456128e1f83c3f1482af9980f22832acf680cd5468e6d96d7c354a8ad6e2c82aa8a614828ac26148308a0683ef1b6071241934ac6ff89a560fc0c3f218907d8068320ac4077701c06520a16e89ab3d83a1ed8a9f08412e936ac3f7b16666029a8b31236060ccfc3f7b0d8b31d53831dc521d2bed31)
(k 7 11 0x1467ea7471ed5410bd873413313482b117c125a220cdccf61109ab6134c48465857728c9a82b1c90511d4e2b021055f0a45612660468c5f2a908422f948828309d115130211519615543326883462483c851c1d013831d208a86608a082847331cd04ac245b0e97b21775889225413927))))
(br 163
(br 94
(k 6 10 0x368cc519651c2b0298826055f0bfe17f805e6e4598f5b4b31e9997842392cc01811eb6821b32f81bc33d33690b31f058cb2a31994f454b31eb86073d337d)
(br 100
(k 7 11 0x129e6fc31c54282b472cc2f3d3116c7abf4e07a42620ce94b6592fcf57c6c211be352f6d0bccc2145b48bfca317e04311c9e8094632964562dd8c262b5d470263d210f426ca1ea6bc938274f48784b31ea78c533657d)
(k 8 11 0x882842110716c313c97c85cc10f08f286a55717cfa3e98c584d3dad95c5298801311a57caf7d392109ab657054693e9890e2bb82f85062a615210c62c332d8036d99cbe14990ce94b6199e908fa318bb70842107054424a8858c69139f51f6e6519949434ad8627b178a3a428cc9563dd866a30ccbd169559042953115c5f0733a51a432b68885e4e968272107333db1)))
(br 145
(br 168
(k 7 10 0x210a8f70a049987b0313cba723293715dc089e966c401d38151f3d90a0f7e4d05a2f3f0b3661ed1f2bfa9073599949c2832688a056a4b3c24a2168c9a29793b48bbf116b28a2ca781821010180f916efd244b4f39031dcba41f2bf034184a63c50941)
(k 7 12 0xba149787e263159429437d0ba03eb174076e418ab6225819c261419b65503eb006822c99db97c28960223e8b10dce28ca1990a098a030cf44a441a590632e7e28c56521dbbe8a8ba032dd12709c2ba259037e07da38574c21650562060f92f11607df090c21164aadb03451748b03ed693117eba2e8044158a4b484b437d39))
(br 151
(k 7 12 0x1632aa305405312902905033c8542f31154f2150d25201c598bddf916b701806ee0be147431b15d052629a268ca09257149526db8e87d431f654cf65b102f92b4b6e413026cc3f3d2f2cc7ad25266329e44d0c62645090516e07ddc8b78b2700cbc2a819e416140909d945422c527a0a2cf841af683f351ecd83f3545032f2ac8ad262114a516368e68b894d2b41)
(k 7 9 0x8210425b4790a4821209e7a95cf7d1502413bc882133e104241614eb3686913a08d24b3e58828430ff88295cf7d39254209eb6a2489691a49677588a43d41052b4212182425839ec829e7a957d31))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch673 : ClosedState 0 238 (0x2008c000000000000000000000000000, 0x4135dfe10000000000000000000000000000) :=
(br 138
(br 102
(br 154
(k 7 11 0x2e8860371b5385aecec588bc1094c6f62d0ba1652b5dc8a869a508704257b1ac06d285825868590dc8370d3494af65bb6218630d0d5810b7b1508a4730c2e2d748c52b4881736b2a5925d2328c6f12d284e449e83f981217b41)
(k 8 11 0x7e84f9050f21db17c651ec843c54431357417c8865a40b4df8a326859464d454b116ba04916bb7e16a5af825a30964a9a1e8865d0b09cd37f161e4608cf4276d1942bddecc7a42d225896fa369ac420a015dc4304dfb4af87592cf6e4fa084f40254c8605a4a515b022d09125129a359b68c424e02821ee2c4d05ab8540d3569aae1ad5e0a03c6af64e1341fefa134f66a758166b3ad316ee519d63b9742af7167282734c5bba69186e0488421c905084123df68466b9f273e82fbbb28f6a54496627772169416f))
(br 137
(br 154
(k 8 13 0x2fe89cc9bf268851b5d0273186c9fe7b268c8228ccd837191b5d2309422928144f929bf978c30dca36c627cd63e4f80a7e6b7b27f8c99e4481d3a239b00f3a231b5d8b324296304b2907a70a4b909fe7e42f62e447365c88c6d7454851d82307bf0ee9c085cc47366088c6d740d85a7e2fee41c85ef6c3d3487aad1381c8c812cc8419019e89dec13a2c1ce603e483fb639c2a36ba7b6b41)
(br 148
(k 7 13 0x7b0527f8828e060ff676055d450ba0fb370eb27f916ba0fb0103589d040d146e13fc067c031ba9d9efa041278322c638d47dac04a084b164e0a53a293fc0515f4eed455d0d60a4563490d6f64d378bf693701f6139af75860ff2853eea3fc090fcb78ebbf049d68a02048e68134a28193fc048824e0fb12c146e9a9044a8aa59d8128b695d1b)
(k 7 11 0x1f4092b08212922fc8a923b88b10a092a477eceba04811ac6fd744b093b02a422591ac400efd744a3392c25041f61149409fad04267c459489212c9fe5d45232fc8a359d75212820a020248c1f47d7e3081e9ddcbb162e87cd62e8ee294b075709cfa3b150656b3b34842025271d0a3527416f)))
(br 87
(br 154
(k 7 12 0x12ca494ba148c918233bdb08c11c56f4b242e948ccc52dc9d84a53837a4c6048566306a5e48564b7b2915003eeb2454a4154d8ac5d099d054320d26986618dae91c58364b128464bc911207d81c6c060c9952d745c9ea0f021fdb0d4033d7b41)
(k 8 12 0xec09054101f600d04146c0925be8128d2bb160be4be69bf0ed421395c2d2c8c12d5c25163e8a9487a0481a842722cf62445018a1b91d809810f93f5d6a08084b233b904008358b15a03021f9f41270ef161b80505a401a09d8048a949021f2320beb788b3d0480c04818061ba5cf80911c29041f4aab83eee44ac2a2c8b0128a3d810fa0939029536c4612c6a8a372f848d85f09033b0046e494d81a5f174dc6da4104f43fe31a5b6c37097d19))
(br 147
(k 8 12 0x9641105bca71902c7b8e0b866bc2087fc3c5a3cea79f17046dba7193310412d043ff666d866472a45884f43c4107b621e20ac57c20848219f00ed8b8823d0536246096f162464118c55b62082963589180612de1190415290542c5c18c242a52be0a885620a8180a5838058cdbc3317e702c156d9bc32674e45824cf410251622ec505bccf33c3fe578979f4e320c47bcf41096f6332c4cf47ca0f3823cf578ce9c5cf4149e99eaf1f2bc1920e79083e7b6d9128223335f3f)
(k 8 14 0x12c020a5882a41a910424229888a021186a58852308d076c5c0973e1a32186b117f6454b6714fba20b6f9ca74b9f0d046db474f0b1a72304a48b805d46474e9236c0b5891ca827d8cd3f28aa30d0f31c768505c27654642e420c9ded87b1ec5c842d3b150642b1ed890a2f164a894193b00c86c92cff07d87fc17c962d3d602b032aa31ecf43e2c14e2e3f5a0ffa0be6760416df85fa1702d2c1e56148c6d2140ffc1302da8a429b6b4232b512db460b8a18155a8c8c26f1c3fe10879021ff487ada4a36d3d410127)))))
(br 134
(br 148
(br 137
(k 7 11 0x418904d0641152683b4181b27f85ac63e4d2f09c6f1b1107c9b16c21d90463830453424608a983160b38e14c27742ad6820ed62170fc876b10b83ece1304762a965e07fc20c4b794ebb03fecf1bdf115d)
(k 8 12 0x7345a5864b18aa2d8412c34fc7a1da6a1ff22acae9828b0edcc3b2f134e16e9da08485e055649c94590be0a5d13c7b36bb114c2b20cdfcd2411fd8abe1236719c7824d314543306934148b02b08f2c10282a1deab05cc26a98562d745d20dfd8213fc66412e98a1a7616a684a5888826b138331545e18b7588288831d384c9c333d19e1ff00b9ebe6798a5daf19d387f60828544cfd2c9503fe266f866410ff9edd80ff9ea5407db8dda26b25d83fe27af9c607fd8c03fe4e660fb13097d))
(br 108
(k 8 12 0x184fa0681d646b608ed7c17e86696028940882896dc2a82df8262a4f2d60a014cdf52d7c25be87d3d110f290244a096ddf46d1985ed6b21396c3d0401372be0616413722213928820f90429335f045814a4820e273d0f7dc5006c62085b2d0b2e61452962950494071f5523e819852c5fe4973163e9541d749d2945e824be62e8555dbf0fa3e0715572bb160fa96d6551056d8c01aa41ca99d00d52824b9e09444255b0f0e6c1252ecaa224282d6c5501a965511b91d207c9e444aa05ad9684b6b12c440755290517)
(k 8 12 0x128ba1464e1a4a2207402aed88880617928befa12829257d0f4133066a3edcd7e2e6f05c142593a9c367d0f00c31e783df423964aa06de3e8c56b0faa8fa1eba822fca45f8a445bc24ec079385bb7028681e1541ee625954145c552db7ae8252f0aade250aadf12062385e4a3593c2700cbd1dbd6c5b2aaea0802f320ac296018ba4ab200a3ec233d6575562c5f17ca411c516c22de3596c27591543b6b5f410a41100d7f112d6f050985)))
(br 116
(k 8 13 0x14760b452de0b928296f0bbea38412105477460a88e0a4d8c5745d54110fa521ec4efa00fd1a7185144500f444c9c44851c3b2e8c23df09482d6100cd55d1a5866cb90be4d22de1213044ec1974297b151755190562e07422de190230a33171b022520332f151d8eb785c1119030822d9a9b8060b90404ec088b8a411148e8ad181bae8b83102b784531171ac640c028ac5c951c410dc638a029066e316f0233a0dae87620c28288e1a8558cdc0dae904c45c0314c533b27f806088bae8061388c19060341195509)
(k 7 12 0x23ad92829119282955191111c1acd465555c0ec443b01cd1f44a8e005746b1e93e4e32aa8208c5c118881711374b014766f062222e3618818460228a6219030622e4a8e0927a6b4102e7aaf1105cac0b888036b410d682567608c5cdc118b9883154dad042e4d5ad5c62a98883d2923195509))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch688 : ClosedState 0 238 (0x2000c400000000000000000000000000, 0x4125dfe90000000000000000000000000000) :=
(br 132
(br 151
(br 148
(k 7 12 0x10043409818027a0f4040fecd963d03310d2f0d4e1011888ac32a179aab55738d6afe0bd8c110c63fd2f6f1fce35aa9abb0b28690d174d49f01808ede101988fa5f8981f6c31607e7a06819780d035303537f97928352f3b86a6953ef1566a53573646a3d8b29)
(br 143
(k 7 11 0xba070fccc3307f83f331b1ec198da1ca83d2ac1ccc0df087e8a1e0cc0c7bd51e81614cbc76cb3507bf290f207d978ed962986c3f7b05a317e0e02a180e27e4f5dade2507f63b5be6cd25683b3d3f3fd853691d8e8d23f33030d019e88bfd3606174f4ce5f8340c4314c0fb5a44310fb58a2083443bf03058b)
(br 103
(k 7 11 0x168d4be691848bc599097a41d9aaac29495505207ddc86a952f0a52b965f9de79166525495356705fe1ab2cfca432f6a19966f45b087e1f8dd187876291972aee148b4441f1a4039b3318c4b6a5e138665e06ad5a62edc435180f0681af96e0114da852a37905)
(br 98
(k 7 10 0xa5bcbf31bc97ec23658c611adf93a9b6f650eeae630d5bca3bf17e0e0f4440ede521e19584f21782f6101f7b192a1ddfd94112908717f80744031fc3f9779ecd97b792a1a9781ee9638f956348d49e955edc3d5a9462907002a32f219de07290328c07297905)
(k 7 11 0x1a52afe255bc4f57610d2ca95350aff3fd93ca407f368735b705e7a45dab0816179f83e3f05bea1972cb0fcbca46502d8a459adb81645e2a189b2d195bcae5ac5b087db9658a69b2f22c035369290f1160186bf80392a951febf0bedd0c031f8ef03531de2d3f2f01a062ff08df24307290533)))))
(br 145
(br 137
(k 6 9 0x493e9a50e18a147d3499c583342d58a462420c5250e18b48c249338c4851437db8a4108db099d9475a1466353910a5e3b314f)
(k 8 13 0x388e58c0a5a8b03866c356894773bd4c1d2f6f0778636d6ab829330715c0e3498829b71a54d3a0340c0e0a6616a2cae077101cc303ab9da5d2865b7044a67f19453322f197bc14430283c43391462262de189281f4a414cc29390bcc4028699447f9bd0cec1c770c4725a19c58721890ccc559486c37f89f243773b074b06c1e1dd1994a3618522232f7828a310a986ff2f0d2a603c34cbde3a03547de28d4cfe6ff116f0fa221c8ce1cb47d0bfe2c07d2fd82a1998c47d391565265004343e83c7c31d1431740f630050e0b46760e1ff3d))
(br 137
(k 6 9 0x4a573c50a012106a926915c0231210032f6f1295ca514129a8a435428aed2c2ca27c7c2f4fc28037f149e2456118b48e19f018b)
(br 81
(k 7 11 0x17b8404110c4025e035a4e10f00862650c4021a1ff062d2188782f41019b37fb78024a148d402690296901404343fe148d40200435a66fbc14892c22bfc4c5a43eb080d69310f0fa2fb04f54359f018b)
(k 7 11 0x19452213b442114c402065e0880d0310978620a3f90ee521081e062ccc4532905004c2c65fde1099431084046a5f920cd1426ad1aad2e2b31a4d62c0c43431212f18452d53f8623eb0804be2c30df994610097cca58ae0d3287d0089da62cb73085200e4b18b52f328a41664006621a5e6501a06250065fde526a96f3eb38b3fbb)))))
(br 138
(br 148
(br 137
(k 6 9 0x1a442375323e2e20b282e650ff4e810d6262edc6504e2c8bf1116370a05c6d7c6910ad4928ac26595c1b85045a40df0af87e2134a2948420921b1f23171122e698b01)
(k 7 13 0x3762c01274383f90a7bc1a5fc14348d8fefac3160fe05cc44870528b0b22c7cef459cda444010333d38bec580bb09cc7cef293bcff16227f361ba7ee60a61d5c2765452e6399f852570d32a292bc7dce64452c8b03ca43090df434f18f47b951ec83166ab047c049c0f2580bfb03aa991f2062c049545f283ee67785f0792e0754678fcc9488802732785c35298723))
(k 8 12 0x5272a5829074307ddc3bc0f527a0f9aa0f7741ca48c01550967e02c3c3f39cf804f4855507c0087b650e6a9fd191ae888238708c44aa0227a5a730fc7a0e21e8c11038f91a189f03cfc170e5188955bc7308f54558902c011f072541046ba118f50c2b25132d20b0382541099333d38a19fbe966710ff227d8a4f421ccb748c443b928308d8c614213480aeaac588b0f5050c028dd0ffb7946462b02d2d061c0fa1c0eae410d316baaa01c2d05378d3162587669015d3d10c438b146963480ae919165d55115f))
(k 8 13 0x8573055d16e4a5d41174c23e82c580530a59557c570aaae08b0b782208fc6e1f313c8ee1b72f06671b757250e6252f0cc553b0714de71603ec4a7d2aab86139c28ec4575642a84412c3844298887f0e0a524596a4f250377f110509419834444afe73e1b713cfa43844150cbc264d61c7d088373587590a5555c2bac8740539867167e5d965de25828b2de578718e0ef0b19caae348d50a1799c5aa80a37814ff60deb2aa4ecd0b53f1e82855af03cf5bc6c551980a7d538b116119)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch702 : ClosedState 0 238 (0x1000002000c080000000000000000000000000, 0x4125dfe90400000000000000000000000000) :=
(br 132
(br 144
(k 8 13 0xbc0697f29040adc88218dcbfc18b93c4f147c883cbf72cf497e40cfa5bae601ae6dd7af49783e42d4825f9b9c50b415b9394bc398bf94151893e0373ba1849c0117c1fa35b9659b2cd0d4fcbd9f2f6034f65e089ecb43d988f60372089a42d1bfcbca469417f0307f1f53398e772319fd04ec6362b24fe0019f6f552f8839f1da298ac9cb3f1841cc1fe0f908a591b166eccb104ec058f8403f26163450341f25665c19978b322f856c53cc0d068a148e63e2fcbe91d)
(br 137
(k 7 10 0xb4166c5c874cc1d7b491ec2db5690b4035ab98035a9796ad28a52189240ee48b439731b07681f88d8066c330e5aa771d9396e611a476361d98d9a290820ad5fedc291d0b2d23ddf8425b8c5a51400a3e49fb7314ba8a1993e693fe8bbdab336061152420939a46ce62c4516f6a76b79756471bb54ede30ac8c2ba3619861e3108f9063bb54965)
(br 151
(k 7 11 0x148065e9e37b283a5f81c581e67bdd365bf6b7ec35349ff43b0ec06dbf68eccca8e60db3ddaca1881b693b407376e010dcb1e40e8ef84f23b43c7b20cd819883ccffa920d8fef8406f1bc936060222c0c1feda5963a3b612d4823647c827fb16a416d07c661fec36827e3fb00dd62e8fec271fdacd83fe868cc82b569b745)
(br 158
(k 7 9 0x40d27db9781a069fb780d084068a5e4a389ca1d14f085e294f03b07f9ca5ee201e586806f08a474210eca4032fe908499292d406af2f3f45730ba061c41b57a29fba5fc0d00f90de91d8b)
(k 8 12 0x9e1bc06010dcb0c4022e804f1030d7101a6f91e429cd1e4c43c034e00cc4a7010437eaf0ffa061a20c06610fb5450723b0ee48637f0e9682d748a4e476148cb963ae609e3e213296a031097e483e5a1c4be45210bd3c2f8793d943cadcbf21cf2abc07f89fa061ae61ec0c2f1d03c9e0bf3c62830681bfc59fa587ab8c581e1a62add06076e7c252628db6e9e2dd14bf830d990790c40d14a418a2c593e0f20d6e03450d3fbb)))))
(br 138
(br 137
(k 8 14 0x3dc040526d8406010c21fdcd95e308547f6c62e8a004ab22d147f67e008027e1b806ae6c95458a5a67c270123e477686f9769147f67e1ed1439f897fee3fb24a8228b1f05c05018067fd76f880fb0288a2ebb560077eedf119516bbb276824ca6ec5826527f3610594272decc671695022f6412969029051cd86cc1779584024e42360f66ff07d847ba3d9283ed6119040ff4dfe0fb08c94412551647ba4e198578b91a2c7f0c270fec0b49d14421f2fe8b7730a986bc44a7012f62f813e23e3653898331fd86961a745e549)
(br 92
(br 144
(k 7 11 0x3435a2bdc4c16ae58c4f8683e2637cb58c6521b93c4f13152e4fe869636cfe5a6edc9ca2fdc8df2d65c973b620bfa18172d04cbf722a649fcb37b291b2d41a035fcf64ff0fe820d27dec4c9f099cab91b5d01)
(k 7 11 0x3caf0d04c1a06085c596020b705aa3280a42297f1740b968a58e652c2199a1a0202acfd1f05f24175d3d8d86e38f542a37019b0c65dd53746b2785f547cd59516a7b1fd94a59196a150186bd529c5401ea9722a9e0a8b8f873e55c912d50a919365b2a0a9fc061b00836c605086fe1525034d527018042fc086e4e951b7321db))
(k 7 10 0x548c43db1ec961edcc7f410906e423dca8f63fb61961b028b1ee541cbe24bcb99408f918088b0103fc9154b22c00cd92c7c8c018f8932bb603ec234b0e77223dd08c74a597cd2e7ca13fc1a2e46d74822fee407df2bd808417f5c81a137303096b)))
(br 134
(k 8 12 0x27a652c152e8e68b615907772e50ed0417e04bc372f84d96e63a121856461174ed82149847407e435fc24538a82a054f055745f4c96584610c3323a2e9db040d1860dfc252c4407da9c2608553d649416978332fe127c14411508313378d866414909042831b116731b036e68b491f1fc1d6333613042ae6c456937cb586f1d610a8c21d875152422c7585657431b17dcc559106b262f8a494e26c5cb749050c62e0ecee4e8b496145b555)
(k 8 12 0x184290302e22088740c24308422983110841504968a4296b0de2a0985a2a123a060862429108a92a382a03cd32a21011c2090132d12063a03f90a549c0a2a961760c0408a4e429514bf88a1206236a09bb527249a415179508a17610a94818c481974270b8a83b9b09c768a1761211ba118301f611171fca61043e36e62287dec0c01a0dfc18e286f9833dc8a1fe1991d0955))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch713 : ClosedState 0 238 (0x2000c080000000000000000000000000, 0x104125dfe90400000000000000000000000000) :=
(br 151
(br 132
(br 100
(k 8 13 0x8b2b0565e628acc51583fe7c740bf4520a1d22e74290262f148b2b09d96a4250a5178a459585e38ccf3e07d8ee63ed6f1a71596dc51a2ca34582d786bb32accc07eaacda6b721547c24aac5938ca291adba7f8b690fcbd5f37c4eaa05d1879f7a24f50547c9577a2acdbeb366a5e0602ea4d6114ccaa178a4ff6d21696ea31f148565adb97cf9463328c67454f0a49ba355057901aa300c247c01faa24bc31849e456598d55a0652318c618edc0c17e92d75cc123386bceb76f653b)
(br 94
(k 7 13 0x5f1a93ab717c6a060fb044feb701de42d2f8d40c142a8b77c6616bd4d4bc070d61f037645fa4be91687e6a24933b2599f8e87e1f960e8111681df82ff3b48a7e1e31c7f9635d98680555194fed43f598d4cda4091bce61e12c243409b515a3a35073b)
(br 82
(k 7 12 0x12a03826b48b178588627fd849f792fcf33f032d32c01da9741bd6348ec3d946512a0684f081207b62545fc2069581ecab605e22630bd1f84560bcc40c0f653f6f22d2a5789e7c8b0375f2ad20f8099995cbc50cc992d9685b461d8f86dcb0af0d5accb4ca8ce1567e660ccfc340c34a6ccebc64b1894952db52f0d3d23f8bb7)
(k 7 11 0x17dbb41aff6e1fc447f2f01a6ff6dc48cf97b0300fb31ce8ac07b29d94676869dacb6e1568c1b0903d94518786ff2d255a46b1faf8681812651a62c8b7f1cc5a8bb728c120cd6e0f73651fe2c0c02caa8c73651ec25e716e4652d4168186bf8ec3b1e21a56b73c4aa4f17c9ef10d030ec7687806ed0db7656f0d2ca2ac9d966995c577))))
(br 134
(k 8 12 0x2fc8fb177328cc2de0bc0c6339ad86b1acab12061b91c9eb6de0d85e39c481869e7555d4118408c48821d2f0301d6b1b0183a17555d8b0820600d04030c68b9b55175d1746b631682220b5b98171135c5a58a827eb02b179e0bc74822573c6e2236054a45341083d622105ac07cb08e8183a17a0ad84860ce82f120ef9ade2c8b037ac5d51878b61fc340edc445ad48a960a596a2eee291516c1fe7cd6e5e2dc2e5e2a0551c154f02fc6e154da97475e285c691be3ff2fb703894125)
(k 5 6 0x29031282e4daad3d5441106360b9284531034709)))
(br 132
(br 160
(k 8 12 0xb63618aa80d0f03442091b339f8ca5b0376c4f553ac24ec0d19d9439ce87484120e807de892f0845e2ab2824ec1f2708298e8ff51306078aa62154c7440c6daa43ccf6e0313f672487e1e8f903f44ec1540d1455492cd4e04b5b384332834fc3da7b40ff40c0389006ff6e18adc32dbdcce97204a08b655773b07d80d033289e5387fbed49550bd720194ed95e1528ccace4e90ad876148364933dc8185ab9830905)
(br 70
(k 7 10 0x36cdb0f6061200c26fd6e523c8ba32adc4910df81aa849e1418050a83e40c250421ed8064913dd642aa09c501eb71ca19c243048083b430480a729e20c24f2925082c391d87485746b1240449552cc66713f034b)
(k 8 12 0xa803073b1d6287e5b2a82504348bc769615412d20c43fd79b48e13c80c1ced2c740fc0ccc25f284209bf0cc0da44b3b29014d22f124d2aa00fac0a120e5a40316de4147696828a014777e0ec25040902e28af051fc3a5e1483f071d3b4b1f0cad2195a45e3b4b394733b0db03332f290db0f33884bc1fc08ba6df2ce9b66616d9cdb03b3691ccec742e80a8b31819f8d2085e4bd6c215541b7)))
(br 138
(br 92
(k 8 11 0x860195415040aa428b5d16c15045c9a50cba338291db94e042670ddb050364653eda181327f8494e2aa78273e5c88d9d745c0b8d80575aa46c24170140495a704c2e36b613c8492aade015204249fe363e2e43f3fd8f63fb4f03fbb99f6d205a40fc7e7cdb2a8fd3c47c81306408fcdb1f0d1b211dc1fd7287ede036048c21408814147c89fea72e95e3f3587f021b72ce7287cdbb93792a81230f4b)
(k 7 10 0x962e2a0192d0405c546c8c20a48820605c548236124f809451b172669e4f86da427e514db208d8175cbd97266954f2122db60b8a866ad1aa0a4aa8b9378deb917150f64222ae45f6c09230a3357b358af492bc842c3a606e5b48169415b))
(k 7 12 0x1bc0c4a27aa84903128de360d84705604740f347586c840b82a4aa8484a055ac2f2e454252798664452c37a7aa81715037455ba180623db9286e4f05c0dbd056c0a8882207f63e5c87fad2c7419a28aa17b59322f111f29096e60741f25e20dfc45bc07f6cd338986b07ca49bf3c1b37044b6550ec03b96beb410965))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch725 : ClosedState 0 238 (0x1000002000c000000000000000000000000000, 0x4125dfe90480000000000000000000000000) :=
(br 132
(br 151
(br 73
(k 7 10 0x4e3b0f4b7032f0ed8a03091e4791edea065e1fc0cf2d2399d948e11d5b82f3f3481c586f903fc01fee137c9925f9633b2ac4e3b4df2c6f271887896add83fd4f15cf3c36eca1a46c61b497f43f36faa2c69ab4d)
(k 7 11 0x1577a4daac6d578f829030db7188d2bd0589c693307e666dad21cd235b683f6d3498d9a282735999a4018693c2c8b0cca4fc639996e0103456b436dbd98f899663f6f89cd231cec7c76a6c8a7e0a6d4063e66aa1d8f203135176e384ed1f23f913a4d3fb4812733b07f9161dabdbf21d8ccda7fd4b04d3f6d1d9787e0b0afd3f9b0666d3f4f0540234db86876151f133d))
(br 79
(br 157
(k 6 11 0x398c6123b84ff2e98ced9a0a03cec0f89054778e1768aa7d156b6856bb1eb89325daa8247a6b3e679b5f4bf1551407a581e561a17e46f33f8c1fe793aedce32b01cd8c6030913)
(k 8 13 0x1bacae13b1fcaa721d87f0933334d411784ec3f2d607e09132f97e440e8ab4df20270ccc019e6e40feb48bcd4319fc24e676520d4261f9e86a0499aacf865279e87f3b095f0255e04abc3f28b7a098e21e450ca1e32898be9e64cca580d9f22dd9c21c67d3c3884e7c341d1d9dfe0fca29585a0699724f4032b47e277f0e8fe76122a3e87d69f104c0d098261ff3d1f49e0bba34e5389869583db50f4e2130dbb134caab3e0b44b3227c5a250d056d4fcaa8a0d5ac133f06c1b0998d3d2c7d555fb7))
(br 169
(k 7 11 0x15e262f0b349922d0ca2969bb094ae6436b7d7caf1789c2c0058e643b37f9a80231690915687350ccd55a824d5a554091aa096b084ca2a3486a5e3b2937c8e1158e9c27615b153403fd2ce43f22a8ab3eb527b34479bb719a0a130d40195825b67c0476979a4093b00d8a7905313f)
(br 160
(k 7 11 0x34a7098782602035a40d07804feec3b4bc261a05a69585f2ec10b9b7fda41fe32934d45db28be4d80a6898310f2f83b3f012f3d1765f655500fc89cf81f918b48060206c0c49e10560c1bc55f09)
(br 178
(k 7 13 0x3e81b3e7a3e81b3e565d84c650fbbf3606cf437c4131581b765515406d984caa3d0ff8d6e4555d8377e7da435384711eb48d6e44fa2c437e458878455389f66c07f60a9f3d0ddf01036063e808367d131da0d279e81be10693cfd2c65555f)
(k 7 11 0xd9e8766a09812fa16268394f4b2a8257c6b188aa3d1a94b48099f01276053eaf896149e878092acf81a092e98c14fa0206d019f2f19412767099412fa1c7a4be108246ccad3efbe45854522cc842f3d731a835290c43c0d9483663eed21a82a0fc89e629632aa90603095f006261fa5954121439e0f389b4fc6a7a29c07364f0f7840309f701b9))))))
(br 138
(br 92
(k 8 11 0x24cf95c87a0b13516d36e02e046921027a043f2bbaa3ee64089ad50b07f3d8b0467a09816903d04a9eea24099900fceeb1d741748edc530fce49ef547dac713544c7f4ca583eaa0bf2f61237d7c165b9bda43e7a5222c371f6b37c84b51b514be63bad54f26383d7471ea80c42638489c0807fbac40849d6a79b136f1cc34c0b5918816b22e9cdb2e82838b4e7a6ef9aa3ea98ec64a98d38ed6291f3d01)
(br 87
(k 8 14 0x95248bcd0b9cf369e8893d1bef86d4d14a2cd4040192e7cfa2067cd44b0193c3627be9faf84a0a61fdf7379148123dd0b04e9a22a6c47163d806a65212cf6acd5018deb9119e8261302d20db1cf66df0854c93d4dfe0fb06e4627c03361ed92367d0087fcf4029e8dd5404d4d5cfe3f9ec4fa9ae87e47f3d83ec277409118a6ae2e6b4e13d8543fa6ff02b92091195e5fe08cf42a371ecba13ba96024aa8a04c257c094da787a350257c9b551bcf8379f0097c3d2af881226fa061f52db655251f)
(k 8 13 0x22a49a96e1d948eb4910808f802199a67c0fe8476935198d80fd10c430fc81e4a0307c1fa17cabe2afd47c86d3988c531f0845f008fbd93fc1b084af1f7bf14b2dc096f026e44606d167b5f0083c7c4df4fc0b0f821690faa894030928a9f25b703cdb254307c548108e2c2508d2d34bf058fdbe422b55c158106aaf321abf8f809381f1303f3296328840bbd8f9e95439ab8574c8a7ba3ef6120a6afdd10e64ae891f2387)))
(br 134
(k 7 12 0x2ec2559c53c86b3705b0e2c92a781d1d8f965f40eb19e784bc12ac9555c5504ad62cc3954dc250c67617874f17c318b8e63d3b1f0ed65f4543ede84a2a9b86efad69a0dc55451da364b1546e0fb3eac88a1f96b164597d16556f43e8e6963e452c8aae8178a95c179a94cb9156bdd1550e1105d4b18cba0fbd518d8bba115758bc2d67614d72d69a17abbbae11d09)
(k 7 10 0x82911792382cd5cd89b035a9f884011f57a299482e023e12aa0483ea18121aa6809389a3a0481f3d4d11b51c222250d652324744e9a210317df51c229085c6eb545cbd830fe571f1a5140c241f8097cb2198d449c71f4065a251f4d55db))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch738 : ClosedState 0 238 (0x2000c000000000000000000000000000, 0x104125dfe90480000000000000000000000000) :=
(br 132
(br 172
(br 98
(k 6 10 0x4d518c6120f9acda3ca48c60f27fb318fd59d61a075a07827e839cc3f63030b73fc93bb7873cf09650023e6971)
(k 8 11 0x3c9fe40a28f341b3a1fe53a3c9166d5781829881d1fe82f0b1160652149fe6dc319d1e4794501352c53ca480c14cc5d3780c1d2687f6e7f90bac5a518ae69a06bc8ada50c41306b39f81828da5785812d33ae200c7c03590096303b91e6c903325e4140849fbc27913c1a0601b28655cb998c244c657d150cade1ecb4ae4f90f6de570393f43e8088a265ca7f980b1ecfebc4d3287e3d0d6900c3f21035c47965b9730e2016942c340ba302caf4ebd9097e6f65c939))
(br 144
(k 7 12 0x20ee40fdc83e00b6e8898636d3b1f492348843e3634b38ce153858a03d6e20ff53a4eb882ce2cf98a18c7c4ee4fa2a003c2008183e47f6f3bcf0ff52319d85f93d81b27ed4afca505476fe4f8045f901ff3f4f8058ee41d97e43997e57fa0d8349fa25e907c818f6549edbe0c25318b2cd3e998fa6771c505)
(br 151
(k 8 11 0xcf18f080acf82c15e4a328c14229f916166251994540c0af0862051dae8311df089217d82bc8cea30a87645b498815e91e4a4140efc056a4314d0a4ef84348ec3ce1311e3464f3ade21a0a06de0a84c7d0f0283b650ec669ade1280ff03ec4a9aba03414151da7bc845278341b0f330bc8b06b49895eb91509a7e17bb8d205bf1de1ffb1949d81db9462aee55e693308ad26228ccb727d15c5)
(br 137
(k 6 9 0x2f3487901979a4d47d1a4c4bf00d3c8a0a660189e0a02a2edc69bf195bce4019bf9c5f81867656f1b3b019a79f9083b036515)
(br 102
(k 6 10 0x168c419bc0bb72f035a405d78f4420a6205bb9a6d78586273217102d46651b4253785908a85cdfc1873b75fae83da32694673210528c9a656f39)
(br 81
(k 8 12 0x35460281a65b7331bc6f492fcbfa32dc1e1a062dc0d94ec03c0c3402a486a07f81d18264209b28a80f248283628c1fe92de722e8360e46b051f4947c84979107468b03f704235b90fe282603524158a03f8400fff7a34905790848b495d135460fe46a2fdf004c9151f19c2a2f10f466b72060f90673eb289842635d19c625f87e1a36076e034ca7651876ca6a198ecbc0d07ececa26de1ff)
(k 6 10 0x3b07cb9806b9db93f4155bdf8183938ab96ee6ba03884073928c8a198681828b70d01b6e660344c54943885484730a826528a19807db9b8a6a8c388d92415eb05406050f0d6f)))))))
(br 138
(br 172
(k 8 12 0x3881215a78ae860654b28098110c569e71015024f26908a909653f09e06450ccd2ca4e94c6642aa1f40d423e9a42c0b9f4860e6f0275212cad6014d6048a55c2ff85d3c0c4f2b908126f03b2c387132b68cad62bcfc03e8b6908398bee8267dd1284f6134ff2dd6a9aacf973af034caa310e4858ca21695b05d1f0a42eb90fc8380ddb1aa4d0d5d730863e4d519182e4d1357414773f8e27b1ff89aba1c5cc1714e49ba7f2d05152364e8a54ce20ede43ece70f416ff5233ae802297b0911)
(br 160
(k 8 13 0x430487e44c23898382b1a42524171a4ce263605c240cfad60248ffe50ac12449bfc086a4f4465484ee87e4231941b490912442560e33cce12070e0280a0ff1f4362604c04fa098dd481ff28c048c3d015ecba3e86ea424440d9245c767d0c436d20b87e760d8c4ced20ff05cfa6907e8b749338989e2293dda92115a59cd55404a945a4186f468c6b05a694673210921b07e892670d83fc3dfb86cd45c058846c2101131b40fd0244df435228130221695b)
(br 144
(k 7 12 0x27c0fb015546b5bb90fd0e6b3b0d61f912404870f66ab6ced224914220368f913fc3f2bf17e36279afc435845248b52675febd93e27cdfa0fb046a4a9055fed8ceba2e1ea3e920fee40c248290c691aee40c9f0d59c1f6b633d24ce218ac022183ec1f039f8700a9201b38563481cfaa801e78ac863f933c860fd00c860500ce3c226fa0f9)
(br 168
(k 7 11 0x10e00ffa49eb58470e0f5248a2155dd05d0e15b58b703e62d540c1b01a1cb9551147d471700d0e07c4686fa45aa83e41c1ac7c1f20fe40fe89dbaa4172322c2eaa5189f2432689b6e03fc5f6c446b06a2f4a059b4af1b7450e8c0b3ac0b34a49ea68f66d07a0bb7311b4174673215b)
(k 7 11 0x891a6802698b0345b4d28c5b4d232ba2edc871a5542126addf8a70327803cf01f903139f01f66d89fa06ce2e1182307c83807fd241c063e9580246d609aa473db2dc2e46220381f0752d4811a32301f2570e02c1cae232e4d37e2e5cc46579a55edc05838babf1dc3f2e623175b43)))))
(br 134
(k 8 13 0xb605c3f20ec0cb717634f01f91709fa0fc89ec606fa3e80f95b8187d0752d480b9b8d8c6577d069bf3705ec657b7035900c1c41ce6fa2a963180b9f77cbc162a1f5b47d0b710fb6e17375b4300f5bbe9985b7d712944fdbad9b84fdb9784c2e07eddf454941da78175b3705e330f16cb721f9d64dc5b710291fa7ac954ec0dbc1db58b6e2348fb3a315f5c462c18b907cb140c540183e4318ff463030d63fe9a94b378961b3e8fa078a779e12876366f0943b1b3849aa97dc53709)
(k 6 9 0x1d8b60b46008114b5d0946b37188ee8c8e19d7555343e8d4dc5533044aa760ecd2360bf22e358d96c3338bee68560060b7266056067e493b554d09))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch753 : ClosedState 0 238 (0x60010c000000000000000000000000000, 0x1ffe10000000000000000000000000000) :=
(br 97
(br 108
(br 107
(k 6 10 0x188bf3e25d24f20e9887ab957af8289c01750c31f291248e472200c0eee284396aa38380c8c108dfe965c8380c2103ec0e03dd7311b42471d17)
(k 8 12 0x3285dcc3a1438603230e9861187e4734b12476742309c2ee6238e83f5744b5c87f20ee55dc57ca837423a33c0496015e522471b2442325828462eaaba10292953b1422e0baa82fa182b0c0c8c1db4684127d6be54df0c6048f563a3aae44ee77e0e9566205c8c311da11384728605aa4726639ea2135234b215a5d26be569c1c7906c9d2a2ca36f41dbc8771a67c8856919531eac0b0ed221fdbd491f))
(br 138
(br 155
(k 7 11 0x10d1c8c0b3d92e5f230508e0a4f8051f63190c4307d8cf6733fb4420abe97b904740cf804d402cf805045700f7ea5235f9115c630712972dd350bf0283bdd78c33d0959c06ed2bda2006857c362ab47b41c8c5c1f00b9e4aa385591a543facf23c094e8301073b)
(k 8 15 0x5e8077b01c3ff10c0410c5c1c148cd724d9c4f87ad03036675f02f9e754f0ce2e2533c366e31450ea6e1d9d49406d9e7507bf538ce9a11c38bf5817073985f00fdf50070c5c1c8c0e849515c3bd78d41dece61c65643d506ebccf1885d17550bf0e360e1575c1b870323471649510c4b27ce488ea0b87f46f3a06e2fae46af1b1885827730e656271bae612ab8bce8077baf21))
(br 98
(k 7 11 0x4a25cbe67da942f42057dbc21fea397e4ff84f9dd2fd4a3fd1237e7a95f0a485f33c6e8b4200a1fd50ddb3d240ff56e2b6791a3ae8384a64ae8923e063366746d092a8e0c59e7a2fa5d9e2b952ad262b1d49078f)
(br 133
(k 7 9 0x239395726196acc447872f41583d08be6523c3ab81bdecc7ac310b1ed0e8f1e0bf7a16652f50e8e0b91cca629a3388f362380d4141c6d7e1c43bf8a73f6c823bf08c3b4f56118761c1c1d15b56a1234d3103)
(br 143
(k 7 10 0x8206a0af71e43972cb7b57244918f11c0b91c88ab4391e581956a5688b965d59a8ab1d3dd79420b05d7f2dd3d54a37e110d4a678b819182838030501dc9050b807220ee59a824e791dec50e791c76bc23e589203051439e4717234d)
(k 8 12 0x934226c98ae1955c2117d24141c9b2a24892ca2b90aa8424e488dc911b818451da2e92f20580c27ca9526449500e1cb909f3ba92be00413f45c0fd427c8362f42aa0b8adba126bcab353d41fcd2bbe784af1aa947fa24afc24d7a19874a2bd245c0d1c14d505daa0e3382e0e0a05922926eae1257d1a24aa8cb5f0059627472b0b24950aa8a11b15e070e64ae4cfaf495f054d23))))))
(br 82
(br 98
(k 7 14 0x1f6f801ad450f535bb6fa045f01490051c2ad08aa92475d070942545238beb52280e2a8f8036a9247050947a92a491d74bc0ae541c0a971072eaa2a3c83e4a0392e25094620f428a2ff241f254b817e87fa0a6fa06fdc20e9201e6a3f920e5c164d5be0a0e8f1e0bc145a02802ba2fc9f31e0e10c1403a1c7cb802b3ec0e862d2cc3eb52f2589)
(br 95
(k 7 11 0x5f2380e11d348c13e4b52f2353724b52332c8e0b07892b002c4859280c02c4809b80d40d651c8dbd0bc0e1662192520a01fdb31a828386f16a5a4a061286a12d98f6ac1624028382503b52f09464d7d39ec2d078f75)
(k 7 11 0x11a6d11b12463f8061b556463685828386d1391a695e7513c4a08a143ba83a8d9ec1499284bcacd44382dd54c2be3e6402babf95e18baa6b683e0bcdfede06dbcb421c3e935f2e2a5223c5e01baa991e3a96535b4169296a03fabe3e064609592230c47fe063a9e8052ac0c8ed417ef9d4250b378908e8f0b03e06872315bd)))
(br 107
(br 88
(k 7 11 0x21a96f449238be07ba13d96064932d1f54934d0dd359317c7b7a2a11f7c3e0b48e4e821f9d52a272b4cb2d35930717c621280717354958cb4913c896842aa84d5241511a0f27d511a4e0e8eae1e44a4e05f24e638ea7f90eb57426b263a8f44e821d40ff6cfc73f5f0027f9359301f1a01afcae58ea234943c2e87e44a035fbd89)
(k 7 11 0x2f9132217c0c5f052455cc40fe8f66be51af7c212bd22923e7211206f63540e2e4492abba8910115d7c5f07c01350177e443c6d1be1e2d60514d4c45f12856578ba68f21680c963c284d47c1e7556a8a6523b6abba9be1aa03226a2f9e400cc8eb6656a8606447caf06f352d91951529))
(br 132
(br 94
(k 7 10 0x4b164d52e04d1c358285fe1680c88781580b23661e579b46a9a1281457858d65cd69ab7bd9880b07d98f22bc88f8a85f0b0dabe3e0c40c561587fa3bc7fa064af60c40c316f15a685985988310b0fd1db43dd40f2e853971f3b)
(k 7 12 0xe42a05a0e5d893dc9872153a856151c9d4d55c0542387938592748b68d8916d49167e23de8989087573178ea2f96463e212e3e93a2159d60e26f4070d707752f07518a0cb6cc20d7f724f91d4b41c9b122e4e4b90298877838fcb5d5ee4c91122da561741f220b41c4ce407de59c2d07750842d073108e310b5e44c0f9115570b))
(br 137
(k 7 11 0x138496b3511ad6623d892d672449d8d609ad66a623b0a948766b1242524a28f8390820a3e209aa48827e0235b2c2af7c1e543b209383e3fbd590c46e158d2305c9c856555c639a8f67205cd4520d49cbc139aca8a908272f0a18107138f83e076b1d6491b29cbb2227953bd7)
(br 87
(k 8 12 0x463c91c59391897a20a387ea81e79124e4627a122793bd70da6a274124c2c1cd72f427410b3702b1ceaf1841393d2441e2b08e46413b0ec0b9312504e41c05cd8270b1b37010dc62118f46e72122da3b291260e4742014726a40af48c20839da48573724c1c2f269260e46164988c02a1b54914d4189250820e1a958461e20883126bb68820f239124d7a10c9d2217413902cb20bca40bbd0f3103)
(br 77
(k 8 12 0x16839d889368831520c1f1236421d42d6d244dc6c26ae039364c2c11c1ceccf1a2a135078d84d5c5d5a9364c8c431e4a526c8cd8f39e1148e7226c88baf2363a88e1e99006ea3983134100e2f3b072f616884df896d411d4390f00f8d268751b079c968ea5e87952d58d89630152e2e93634d127b5d122bb2d265a49d09ca280f9124c82720646234ac91468792211827131a6e2095dd444c980f41c49082d8909a2fb07412cc2d3757390b25)
(k 7 11 0x392d6d570392d6d00d97fc84d4ee3c402725b2a7622484269225a6e16d9ab848c49b8c472168bdd64c2c0b1963505b69aa1685f75972aae0e4b440b6922f5206ae55243d05ffd76fcad09d8027535e546e96bc5ae6a1d89ed72d1d624d7a1810bf640936bc2d26ee84df52f0b9323031b30b0ea7a1c9d42e4c1d9a8bf0200cb512ea1d42637f8d8eb26910b6d41))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch772 : ClosedState 0 238 (0x2040014c000000000000000000000000000, 0x3ffe10000000000000000000000000000) :=
(br 103
(br 80
(k 6 9 0x258b249124b2329bcb828fa3e8dd97143a8dcfa963eb18370cdf79c5fb71d4c4140c3911e5c47019ce72c610828b8b7131646e0a108b8051b99be8cd3703f2e77d275d)
(k 8 12 0xa511ec642f3945af64a334cc1681dec5f6e6a31eecf106b1377be02894466677b240e448648c9dac094ce2403e9956663a014ccbc330654c331ed0918061908cc73a838285e4af6620b52a6b890ba19c91d58c16462e76bc90500ac627251d0946b3247414bef42d4f4640cdf9681d1e96b18199b5a92816d09e91829fa81807421195e6b1ee48c866bd490c33dc921052904e0fa4e91e59506f9627338915627950fa3e02ac998a63e8c819c906492a60ba63a07df5221714c14a403f51afa3705d3c37052397))
(br 88
(k 8 11 0x3593a5413ef5419b9350d402e49d4f41f27410d987285acd40145e75033f3d2b654a401cb1f44e4532ccd1a8fc9c04af65ac88a490c8a665bdb340d7c170c4f5051f58c0c531380667ab1975332acf6004154c22a054c1e9023aa600a5c9c7fe322ac3fa6589d5fa8e2385dbf03f25d6370814645294cc4630105fe0111467ed0509d92af9b3503f503ff67124bb5e1d53cf4250b838751fc8628f905cebd633a6cd40c9b339f51a4937a1d3)
(br 97
(k 7 13 0x50aae6d1a21084b2018de7c290e9ed9c1d3187a7b1480240b259c74147b35ab80ffdf437051d97531900aa63d08f5e0fb8b2e15facaa12049e450fe82a98e801e791ebdecc45712c31af032ce6af6721e9ec1719c057d03a13287b0cea633e48e8295c65d44bd28a6520643e8ffd4e5c740679495ec578f89c357b5733)
(k 8 11 0x186437896bbd15aa672929ca164154e5c7573197be0caf9be3f57ac87c1f6f58dd4b4cc033937a27122d1bd13c49221b8055319c9139ab584f8fbe859890fc88037305b1218c0dcf0c3aea1a86710808073e3e66806faea4e668200cf42bc7c654c2507b452c818291a21373bcae2d0fd0e21c9193502fa9818c903351f1b2077a0b40a06193d75164af17cbf7c578e8f42d2f3f2bc169f979a801c3065f419af178f81642ec65a0619753329))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch777 : ClosedState 0 238 (0x2040010c000000000000000000000000000, 0x3ffe50000000000000000000000000000) :=
(br 134
(br 108
(k 7 12 0x272f05b2a0a6abc305afa4e66e6175cc1fc8297c280a0141e54d635ab8dd0181d3b0618c05319ba9756fa2ac433a4e6609814f17d0b80a548b80a6b7d4b5d73d308705771742d878914c2e8baa24f7289570973a4a89ed4c76f84b9d275d14cd527274752cee8bb875666e6d215d456a1741fe25cc3053de705cbac76618e561c778d25a7a2f3329)
(br 96
(k 6 11 0x351485f69050016adcc8d2735d3059ab3334c5344939ab49b8ba174d43f2326986a166accda4c4291882e2081be852693775)
(k 8 11 0x199e65334c660a3a31875536482948326302802dfc28851d07e465cd7402e98c4ea00afa5fb2af744ebe9382beaf4cea0a3a2997504cc1c5e89e14239577a027af6a4f0b2a1f5d4751d05bba0c53cfaea4b8b72c55ac9f49e14cc7518866fa169b8192d39da83999a7ad43337053242720a1466e6ba6486f312d0ccb73aa0b981b4c49c642ae866428cd3c1d370c48e37e114424c29d44da989c1de75933030891d375d6f069b5313a83eba97c747369331bc961f0744f6a0e83a3f93385052f)))
(br 139
(k 8 10 0x8aae37c4ba86f871521442f1978d3755716ecf951430e51d3154f1a6ae12c49a6bd15c9c8428ddb4c48ddca8a37a926e1258b220d2fa4575042f662de226dc178a73e14620d2292d6322a25d4963c214482144dd9137a50884275ec4dbc28bd1a6052442119a6245da483ac6428d517cc1708e47ac54912f6242ecd49c8448ca8c7f112d6e48dfdd9a82691bd49375d)
(br 154
(br 138
(k 8 13 0x5d010d8ea9e0d93c5ac62e87a821f8c6fa668a12866c6054918d862f58c1f66983a38d218dcccc077b0bfe9d334ab9c6055f98c5d12afc3363e5066c6e613e66c62a0675685632fc9181823bd00fa6439c60ddf885f56307231521da669010758ddf839ec0d83aeebca8f6730f64a33ec56f6f28bde70081918aded1ce6fd2e81b9ea8cd1924abc569ae940d5c2beb8052ba28ae0602a480838f88240883ba6bca8d72769031eee9d59ce4ecd33730944b7309da7de6b83bd84eb9e987c27695721)
(br 108
(k 7 12 0x508874c2137215a68e0a443ae8504f272101b486f89c8f2b0a2107a701405dd12cc608c1f8f540146c1f860c69109ee69cd884928e429a5d20fc0c692d10f68c6055f4f29407f98fd42329c8f93860c76ac0b4be14d2d3277d3334c03feac4b637d1a7da5f4f8706aaa485cd2ca108d1c35428b973d321071d663a10c807f98f75528e3a05f9f36f5f86ba563035d)
(k 8 12 0x420b861cc6474d70ef3c6b909b80231032148239a5f4c316ba5c8c118ce8492031f076330112424c2a3cbca87b851d873d3209990828380a066bc0e35c628bc6217d0151c1726a4232075d35cd7470c806f4cb2d77335213729419b982879eab986af6323547c52189dec97a8cd5599ee94862372fcd29181ab8ba3bccfccd5548de07e13ac8e215d3b11c47e30d737475d0252fc8a4cc7989fa2fc9bae819182e9e81d1492618663a39e141d1c13c28cc840cc9fe4fd03052f)))
(br 159
(br 99
(k 7 9 0x330cca43e00a55021d9665115270e7862cdcc9ccda42734873691c2d57327330d2ee5c89c33697315d31ec59a28c7c303dd9ea54913487e5e6617879a9166cc6ee60ccb4d22a972785)
(br 94
(k 7 9 0x18f90a1a6cd0e2b2a00fd43b1663a2a8e1d59c6e3a81856874c249d87d4563943770a0bc0dd41d4b6cca116a88a9e96e050dd5c169ec782d452491cbc1bc747a5aa1150025f910fc478fe58756ea0ab482dc30e8b32d3f2f0333)
(k 7 11 0x118760751d422ba606e0312448ab484934db8338923c490507973d522ab1a49c561465c495c6932cd20a6612e0a0e5725e24ec4b82b3c49b78510a4ecf006d634b98d2ce66758ce8a03f205a57081809c8037300c0ceac0d7d9c2500d4405d47c198be4155f03f15330756f153b1d00e6b9500c8e4e05f2a17d17d242d0ed58d6153f33851d46b0b6accc3349692f)))
(br 99
(br 169
(k 6 11 0x9c87a951492a7b14dc828d7cf448546a330ba597312dee149c25449a62a11f9e7a4705af6153993c29a61f34f74d30f9399be8d71507d2d1a93c29792a8511e7a2f293b)
(k 8 12 0x352959254168bff9eaf272542e8549cbcd75c488bccc8905935890fa5ae66612dcc59d77b0065a00b6ab25a9b9a9793c2902166accc0de250a33736b82bacd9aedae6a5f8bbaa288ccb4549da40c86913ab9b9a8f70a3d84ee666348de5d09efd4ae62ba60cd0e1f3505e6ab209c54953b02e9d8389e541383979aeb899479e82d272f01e5413b985a5e670a1497219be866352773d30c33d2b4d5a78e5a976046a95cd4761aae76a2a1cc5b6b124e30ce72fe9875627733369e1))
(br 169
(k 8 10 0x1ae3523087230fe82a6b7a118fa2715d335cd92d4bbae360d75c9cec558abdf0fbe8e99827174be6c332aef5246b0cc3f7a0d8d64e2afa67af43905fe8353be974590cda93ebc28b505033677d5aab8fa750faa60a0cdf4eaae04a057d332f030d446014bccc05284be1425285ea5e76ba0bcd40297998bd00cccbe140312ba8de253b8f00a7a515a87d6f1f40ccd5db31572b0e3a8ecab2f331529)
(k 6 10 0x330143318c78ddbd24335aa3866375a896ae32648b40cdbd4c465e150b2316f8f2acfaae06054573703097ee1bf89652417c8d44c828ea38618fa3ae73257195d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch791 : ClosedState 0 238 (0x20040010c000000000000000000000000000, 0x203ffe10000000000000000000000000000) :=
(br 97
(br 114
(k 7 11 0x3557950a45ea9ab8586a02e353fe80795bc0105cc48d355710c430b9882b9b35077b0c40c8acaf37ff286aafc96f14c332e29862560e3a21c04011325d244987fb1bd92844ed91f92757365cabd24af07fe0107874310c0086d0c1c6e1595a2fc6098d4cb93033123)
(br 99
(k 7 10 0x66cd18d982a4e166489c4e81fc8a839aabca8aeaf0431ff8141e140fe41ccdec669a82a0569c439c83eccd03dd171662a851ca17cd0862cd334bf76666fa0aa146b7202ef70a6682f3a6627f3d9a1b352773)
(br 89
(k 7 11 0x1ccfe3252e771e3988ce414918378d355705d5e00c5c5f00c5eac025c8aff505972301bd5a18e80a67c1cb9d91a2ad0d26142bf66c1560a2bdd43490ba763723cac49099cc69a838fa3e91b4f66529ccaf1d5d08d440ac5c371ad5cd90acf7d194af430af1aeed38ba485d318b87617432fcae341c991f41d02eb6788d1daf8715)
(br 94
(k 7 9 0x3bc1dc9014f61d39ae8331d07f2de02f78672e19b9c785985862f6a63d9a8177b142ab0373332f4af01d09b30e46ae50866b36b1732667d08629b46d98596687103665090205b31fcb78af87971d15)
(k 8 12 0x28380eae6e827aa2a10e478608f0c260e2290e86318983ece4cd188189183e19de152b9a831278cce42a26061595c75074ae3c2484fb5c633d242671a1839c8b3a72e9443a85c761c541526c0a8ede8470e565e82b0e860a8460a8eaee693e05474ec2e93560b9bc6341ae93e3b0ba48e31737802375b855744c374780091f18dc0091839c8550e9634014c4ea55904b3016ac74cc1c39988e666ae1ca0ed60b1addc00eac14334303f2035d731565)))))
(br 132
(br 94
(k 8 12 0x304d1f65a1d10d7db40795baa2683c0c098acfc2b1b04c43e701b56d350eae61d8e90a750995ad14514475b5351d487455f6dbd122130f0875e6236a1c2de310c314506c269e0621a36bdd409a882631b32e4132d87150b114be03ece6c1d8150c577a0add45f91872b46a5f4909e2c8d403ade1e710e9c75084bc768a620fed42fb68a8be439be40f9baf133300a3691158cd0a0adf5222a3b95)
(k 8 11 0x11a1982f27352116a073324c15bd8d24c218aebc06669a0a86a0280a86be66237442183ef82c83c1d0c9703c69a9dca8e83999a68662f8d6f4bc0d93908fa2c8429e2c8ae349115bef395a4693856fb9e17d3c9a108f21e863617d3c3b17a1a35265614af24c1c198186685074f026ae0ade83789968be4e3417c982b4534564928dbd4d15d7a6d32c8d57391cc02a183c289e430ae34565439a18ac39958b20f3c92ab333c366a57da4e2ccc4565e10dcc43770c4665e0a1641fc24f91210b))
(br 142
(br 96
(k 6 9 0x6d35a089e334d53415f18266a95b1c69183796c6884750ab2800e6ba84cb91d2e52b7f274d1acbc2c669982fbae68588a2e89b6af411426daeb0e0bccc13356b29)
(br 88
(k 7 10 0x1a81e872aba0015f0ecd41d0c09ae80e00f1a1c69c8439502cc33529152a40613de457c61580f79098ae3415f192a2a9eba6a8b28fb17c3f227fc5ea145fbaaba2fe4658d46c0793deeaf18ea1d7d4ac0d0cbc15f399633013350e525c8bcea55e59ca3527434d)
(k 8 13 0x32c19e4320a4951d15104e50c791e43b97934ac3f21043f2ba04e8272151d82d3b8a827413905e164a8e904ac3f2860e4284d851d148151d0644315292d03a64c54bc2c083199a95857a4be1432d0cac33151d07bf0e4652e8e4205b4a537bc33428ec06109c8829a0ec63286e79836a63b10caf8c03d97cc0cbc290a4c9850b4cc75347705b2a3a02cfcef0fe45a4e1982b8dbd1d2f0b90b87358951fc866952d1d29156f)))
(br 107
(br 85
(k 7 10 0x2689a449347ffc61cce4618285b8157c3f32312420525a19b988d34330a5d5fc9505b2243120626817a541198972349ca807eb0db46689210720433a54a80a912e44ee601c5c4eee4214ccc6edcb59dec900c19fa2f6643dd2d813bc432d06ff05c97f2915)
(k 8 11 0x469d49c063969b26bd05489164ea0eca4b83a83f5cc0c39bad7a6999120141c2f900a0fbe6610c8a17cb7ccc565474bd344be662be5868b5de89e341fe585faf1cc0ccd34af1560e8dd117caf8d17c807970a9968624d0d7c03e4c1cd5571980996578ddf952302d4d2cc26aeda3a88c56b45d4d15f6dbd2cc02590fdbe01477457c0df5e03734d01fd57b988a0189b6ab82d1d15753337cdf331183a04fd694d177159529))
(br 147
(br 82
(k 7 11 0x2153401fc32a65890ec460cdbc33231ff97f182f84c6f1fea69992e2995af0de052901594658900a1e5d062de1182999785911996eac618b7a681893cb0ba056533067be859507002a7978d16d5589e18a2a6ecca4ccdf116142b8d9515)
(k 7 13 0xa4cc3dc2ca9263584d6d290271a477a448bc0997eb801b288625042cd14be2f89b68e35702826de5e52179199b2cfc1701303014d04c571a00d3442824984f5c337469c1b66a2b2c1b1379e548d35c3c151040d144e149c331264e331351b9602abfa20aa5f7e548c27084cd04099af5a4e35e580a0fc9ac451ce462e2a97958507))
(br 157
(br 82
(k 7 11 0xe01fb7a331516b7a5d0ac68219b8876b12028660ac2db72c08c3d740a760e37cec565402bf807eca92a662a52168f22b24d7a334304347d87847da19bae918669b88a2a66de10ed493070063f914c8c934aaac1ccc14bc2902c6b2601ad46f37bd03c29919bc0c6f37334d)
(k 7 13 0x17acd332332e3405ccc8c7488ccc2cbd2a4a85e37053232f032852a2a6652198840dd36f403a68be4c1a26b9a9aae4a8d102a4624dc9b1ce0fd1b669a908580fbd05c61878076a07174d7bd33432f2ae54219c8e3075703d76346684d5c27db94cd35934d2305aa58d0d10b6f9b8e1228d9a9081bc48d4347341dd42c663ab699a13234d4127))
(br 162
(br 82
(k 8 12 0x8642a4c2d33651bcc9052910cc90eb26332d65890266605cce542b4ccb4a45465918530299b28579ac9b2c1700a92870b2a0e0b489c903df8b275630a57a0cdd59662de6690ae6217950ccb31234d02e625d0cd7a8605d452fa19187e4890a857920ccac2a0e19af43342af50c8efc4aa48299997e4830fc88be64488aa6235fe8ffc1b24845333117f89231816f194935ed98476a25615260e328e929df838be65298fe4532333052f)
(k 6 10 0x33230540f0a42905941bc9366f499858cb0713c2e66465f9bc13c1effa4351fc807198b91c2978f607951661648835532f3329))
(k 5 9 0x8512a3ab208f2cca29216543cf64102d0a650920f859507))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch810 : ClosedState 0 238 (0x240010c000000000000000000000000000, 0x2203ffe10000000000000000000000000000) :=
(br 134
(k 8 11 0x57031734b15c4b0cb9d38a8150387e4de37aba891acd1346c150326f275751370dc1d0df1219828664126e9a7988c60397a9a0a34b374d0ebe03f271ab9bd3c130d8df366ea206019a6410705ca22081ab84da0e240c4169838d31539c0dcd2c0ab99c2ae3213c64d713c1e2b8a171de3fd15fcc03ccf0c9693890a81b181d371a4521e0a9a60e2e24c2eee15e1c734d06f9f18307c8339b678d233e74b03057d)
(br 114
(br 162
(k 8 13 0x35513eb3c291a87d07c99e844e36164be0fd1cd2c5115c64bf5f35870bee617abde90e51033730d48e1d7c3689d0e46328643af4067a26f90d5143f0ebe08c577e635108c1b0509d5c644c290ce1c119995c012f94a8866297dcd105a62b90ed241699a8416d668af0e022bde9868f3274c57064b61ca6440cd14fc2911a8873333485a531e0bf4a299a9986a3329067568169870a7c64301c432327e8321f93cc328932c8dbc14af685125e8a6b414742b97e0fe4141decc915a0a0e3a2afd47b3ac4dd39ad5d69d635a123d331)
(k 8 11 0x29318f0a4b5278dc8d443798be82e3e91e62de28866297d632d0d3314f0b8dc0a4c63c3708cae56a21bcc5f514675d85c290a57a56fac74205f87698f00a3f9cd7ac656fb1217b1e372b11e563717ba63981e1c5ce45ee9a1c875ec7c88138f43af8022b046567209b353c1b099ba8858b56d5e97a572704c57118d8271b098c53c6fa61baf467368ae4e1bde8d89e6219d3c6e26a25e86f028eb4cc5f408c4cface2ada43529b58719))
(br 139
(k 8 11 0x520fab89e7d0a8fa09929c8862c898f629258f127c6150955c51129ca3d14b447de825390963f4c3eab8fa25391f41d258f6324d0e350ed26572715c2b12c7dea2d097a1b93a1c370d30e275e9c92870b19585e4afa2ba4c16ab30e3135698f89031512f06213515734c54094b55c5e84d44bcdcd305e1c430cf0256a2578dc8706a5b260e4a72098de072b9597a5389a1d642ba8b14867199ce7eb22b7852566210b4f5e49838ae29e3258f0b)
(br 94
(br 132
(k 7 10 0x12a193c7d2f80aafa196b180083cb5e46eb9862512ff78e333f79262a5a862f826a21bc547a629e162fcde622884a621de4b6e11feeebf055f43144135f2cc1d3483e426629e061bcacfa17eda870319d0c5b9e87fa03255f056ae0782894252d790e657a117c25398e96a6b5a1e8542c3cdf82ade252d3145)
(k 7 11 0x4513cfa7e1f5bc4a051d0645137033a6115bc6f19514f065f45417c2d3c457d05fa14fd31142bb58757006cf70d4419968e867a69e0969c25115f604128c4750e430502d513f1bcc905128e9dec9d34f7f2fc04cb53c2d7d3f062de251f4b531051d2f056134f3e89fa60c80fd7d875703))
(br 84
(k 7 11 0x1c2e3029c212f19684a0f037d04a4509626d424c8c4e02926bd231db519646a206508ce39896d62424d7b6ab25f05b124a065e9ae0f930b8f43062a238cc4940c4ed263a02a36a21960f0a2cced263a628b420cc744f12139a4ae0fda4461d930fb9a2f898b33f0e989981893272f8331d24c1cc49314dfc93d724cae6201cb93f9315510b4f)
(k 8 12 0x8afa3eab8fa2a35c62432308d5c5704c62662a0606f4c8709fa742c63e8951466e99c70e160cc07412b938361366e98fa10c8eae1c0ce4450183203570a99a3e838030f2643307032ce03570129c8afa4e0aece26508d85701cdd31ec4615039421957873904502c33a64f9e01f2c3d05b2c2fb39f74e846ba2817a64e36478cfa60ccfcd7ad6d09522510ae061519271303a322095d441e80855f43e81801b9804ceae1519d3cd4f1f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch818 : ClosedState 0 238 (0x40010c000000000000000000000000000, 0x2223ffe10000000000000000000000000000) :=
(br 145
(br 139
(k 8 11 0x17437037bd890032a0eba4a06315079502a3b7afa0c5342f624ad740993c895d24456fb2a03c629e162a08e557a05c1c2ce61c038e4431533e16540a8ede85703b14865799c94c418c4e0c13433910c542e3c5394e18c3a78c62b7d151f44b08c94dd34218a88625318f0ac2b87e40b4f0e8a97acd249bae99e21d090e31210862e27a0c4c2c5d03f207da3e0c01434939d3)
(br 143
(br 132
(k 7 10 0x930ce14d249858661985a78ed1ed9ca905490940a061984b028a85a78252f10c06263b0f67a330582a29480b2f1d80b69f39ec143fd8cea707d8d2330042fb4b95e852660085b4c150cd334cd2663498b2207afc142d3c843324c1681998e84a052900c42cb084cda41241474257bd34d)
(k 8 13 0x2c843d4d03482cb4befc4625086910304666178064b570b4f3f0f423330420a97a78583a881906414a2114dc953444805330765148510cc8d0c334502c669e5e14a4c4634e5af42508c14cd340c74691a4f57a0e886052333194bd1a4f536d40326884e4349e87e69330a45c829085a7c38062294805ab6515c7b198290865838195c6505d226921154f01c0fb2589e10c8cae66060a94b732b8b90e39df82909c881492288445109b887349eaec02334f00e7a2b95e0ef63241443aac141c74130b957966923034dd3))
(br 131
(k 7 11 0x134290465e650b8e6234d3303134cb0cd340c059482f234326aea8823330ced426884cd761c00ca4051705594f4ed03e0231948b829df0079e051f65337d15c2a1095c2a6e14884657d031147d21908cf7d2580c1901175dd3)
(k 7 11 0x10e0a192b24d9695226f495ed2521c51439587d810fa872933134500a0621042ba3900e5606a20158c8a190642f2b0bd232f05031d10b6e33852da21cf0779ecb4a8cc3c09a280ccf19a557a420b1e1186652210a42d37c6b12460c873df89699587432240a0c866070cd7a3a0afa2b85544198765))))
(br 153
(br 139
(k 8 12 0x2709e24ca138580a8bfc2ccf24596164a7d02c040041c01895d124562a3a0caa376016b1fc6a5132c04852110c13fce4ba4a8a6527950bc230bc9a2ba8857449345f602164e00352cb2f26817ae93496247415136244612892a30a26a085126d280ec488c941511a89785b5de873008397a4505d4a164b8d24a9227909c80082c1e9c5981dad74a22a039a4825794c0b154b123422114594d55c32925acf6249947497428581649234dd3)
(br 143
(k 8 12 0x10a69031be3a8a0b2f1a534348eb284b12979344d6b0a25e4290a35454d1dbd0bc4a230165e650fb0ad7210702a0625c5a2a526502fb0b2482e00b5d3c0cd7226ad146f02b29780322c2806b24480a68e99aab29566d205f88690301007ee05cd20736b2559f515accc39058bda745104010709fa6bb36b4cc0c050cc549b278fa17455729019d582838e62a0cead5d94244d29e72398a85cb9896f60e0a3dab909562cd42fa8a0ce6cfa56b4818d2ca3c66cf14f1f515247b214dd3)
(k 8 13 0x16ca8390849a486e55142e136f43303c6a10eb843253ec2ca838934d0a47d6533194ab4dbd1144297feec851ab5cccd705e89a70d9ade84d51128ca457ddf11473ac8d23286032a3a2690a69651080fdf1a9be351d13756213ec2800a18c8151a8d9082acad32a4f6a00b4d32b5c28856bc887401c886404134cba221857d3304b39450aebf3903006457d054af22522ba44337d650672219be80b573921d3cd)))
(br 157
(br 139
(k 7 10 0x7275b3c628a0c7b4892482d9fe18d689876390ba7d1d1595054722e816a31e1284c8f49b5350c4cf18821cf7d1463c1087fdd6ba2a39c5c7d1f68514758b8582e218a86bda921ec5cd2272139d30b5892b0ba1618df43191aec48781672449c6070b31cb)
(br 143
(k 8 12 0xfa390d7ce916681845171140b3d4f2f2d4ae115f49e2a1acbcae060f42ce14904c0c3b3ea2c7948fa2293edc6479e9be568f4fc91179a8b756f3b481a695a05b5cd27a47a1cd4842f0ae065ac7949ae0b210da3529126063a9b7a1a4165e498873523025870ef58646f1181b4a6e58154f1aecd45249c8489193f4cd050323c5099a1c548708cae6606520a8d434b99990892190d4a6298d35a4606214dd3)
(k 8 12 0x95e7099243fe10e782e0fbd04b494512b9e9e173309a4f910329ea22685ce43d032527e19e9e7a131f7d05707c54653c336786433170ae32508a9486642fa0192e322480c24838f8b87d0d4662ee6572139d3cd0da0c9af68054909892137d0cf08766be783a270f25426da0922647f3ac8c6495109c64d50c08d4434c481e466d954306416b6a25a421a889413e78c91a6e5832249099e19288fa26074ec1f7d17a4a287384e259673b3c271e2544c1564098263fb8147b2d44cb194333b5)))
(br 161
(br 97
(k 7 11 0x452932801ae9c87233ce42a334f1f00b5d510c832fa520c8f1157d65cd0e4199c8188a0a6162a9e1990c0b4f21c668b1e52028ae9eca3c4146f90d38e334f07d0ff7c524322fc3fe0cfb81c097a3310e067d81454d310621581174737a0a8bd5d98c782aba3b6057a729219e9e2aca1881d5d05c15e4a5a78a818ab8952caf41096a73fd815634f17390b8d)
(k 8 12 0xa2160c89aa2135adf614853f8254d329ada84a1c84b12c60d70a4e8a65214af390b8d08d8720474d4198e9ae144f4683a8781690a2874f0b3111405651650a269c84d856bbe80b0cd14a49b1e621640c018ea3d0e274301e3e591f4a30a9a10a4efa5165b50e41db121e4495ae82789059c928720165f0a119c85575440ad0acf07c4b199e0f4532be8188547514390aa4862150b8f8dbd))
(br 165
(k 7 13 0x3281e8a1442b21f848a5269a6c788ad71374df4c424a584948878ae56a21fecd3cf1143c56fa12614892b244c451158f8d0bc9a124a429e58f1bf2a1e8d4791291a572a2ff0ec792c894be9c36236cc7a4291ba2199ce1fbf2afa3a468d61c3d234ca213527b506b4d7d10e796687a14571a2c8169e6523e34065ae1419094de23036908ca11dd34d31cb)
(k 6 10 0x51016a29e1ae15f43b10ccc971a9199a9585b502e929f48c3c11ae95856253910c6be766c2c684d354691e17a069a6a8d1d2047d5599c28064f07d1d4dcf19e982f4f0b31))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch833 : ClosedState 0 238 (0x20018c000000000000000000000000000, 0x5ffe10000000000000000000000000000) :=
(br 138
(br 100
(k 8 12 0x931035a00604b440c9a3b687aaa1663e0b9ebd82d351d45344809ec98173f3b922172b436eb7e016d5b0890113e1747350348f67aa2cd1c03a20080e2f02d62be04025586805488ec04733d8baa922171de68ab40839ac2d7b004f64f4c68818ca4b0846c5903d31841a59034362eb63597e3291e7c5d54119b4b4062ca351c7b21251b40df5b3cea3441db4b4ad1220d4f2d0300c68b683a3855918b4f46b0b64c1e2493210127)
(br 136
(k 6 10 0x9304f1a03bb9d9292a03c9c78270934e2e5091c6b4aa49d8381b171dcec374c43248943689c2c6cb3a706c0b491f1b40bcd33459308d93879836a35857cf814ea961b0b0d5b)
(br 154
(k 8 14 0x2a8253441f04577b0c655dfeeb9e985f8583b04252bbdad8760115d543dab872b748675cc7307d301b0b0fdf8174e06c2c3c0d92c2c356ee42cc76ae4a2baa895573982501d7bde98cd2e5c61a1618e75ed6cb4273591a19e06472701071ac2fc1e55555c004b416ad8110213f65a020e4e6b931439e05fa9d13e058c010333d1c47009439e937e469420257d3802807d41efdec50ce892cd0b0f33c365500ccf4705e6ae8639d276fc479f0086e0f0b0dd323)
(k 7 12 0x1380f26d309cdacd01e4c15ae42c356c251681cec551d4168386edf8385fa224346e9683a580939ae4c6b0b49c55359422041cb49efcec0f0280fb10c5a0f720b43c9c274025a1f222e801a13342c1c078586a58961395e1ab200e2fd17c891072d012544091c1e4c1dae41d241abe66a542d27093a22da10fbfd323))))
(br 133
(br 95
(k 7 11 0x6790487904818e8412711d420480cb411968583928f6071e4127a048342d0720938f23c9281a093c81d98884b0b9bc341d80ddc2e419103a0e0d0027a82f20760c1a1ea0848822586c365d6c4f2fa9c02e0c741c5f7b8f)
(k 8 14 0x891e5211e2fb790531e12568f2224a3e23ca40948ad8587923ca4f4570ba10035388d98571104ff015b017d8bfc7e4bd3add9858681a0b8480bcc8fbc83e7b079099321b8eaf0122f3a3e221687c07e87c6cc74eabd121a16b612a44f2093b1e41215e22b63e824e23d7c0191244910f5a92802b5790410badc883e415abc97e4100c036a7b816021e122601105adcb88e149040e44943b1484a01410902903b500c0282f33602d6c8f5f0ec4e8f19406b7222b8a482120af7e0e09f6d127f8af7e3eb5195121141791b6d))
(br 98
(br 136
(k 7 10 0x50a240530805049849c6c440d2089515048eec50507d313b52610a9c5a5074237e0e8b8a9282e418a8249f2c8dc83490b8281a410239e3ec2aa1dc9d821d3596a076d1542bd9e0f110db31acdb021682e6111271f5b)
(k 8 12 0x34bf259264a5d97f9e0d1b5f176cf4b33c963417c5a0e460a80de100efc1c74820213abf06abd48ae2ff3c978455e316c9d5f83828aa1b5d17056b725124569669af8b6251dc52061e03801939781c8c52410101c17929c22f0777208a413978ad7a818391e2800c9cbc8cae1785494b608c5bc65d3151abfe10d682009181838bc88be0f004030f1242201c140efd040101840838ed088714009583f90500256051720a0f7e12954291b83011bf375d13206f84060e0a822489436010f1709))
(br 108
(br 136
(k 7 10 0x5980f0d276082e0dc2c364d6c0e9dc07e85869220e828a7230e8b83e98b99f1fc3a9d64817720a1580583590ac2b9f1fc3a9d050d354940d274140d9f79271524a550d86aa7c1fa4eb3a71711)
(k 8 14 0x25628ac4e3413b7a3906be2fb145f290349d0348f7e0682888059d5b01411bf14aa8bb29a623e0d6c3a0184e88938be0c2749f4c276ac3e2d270b4bc4475bc9f34c221d050440b1d13074bca4490d81b111393fc252a8379d1b832e8922842c01271b0f170901ade34c523a0a118a4291d13022460374c048b5bc44749c1b138028d896760c1b2aae8021b0d1779294de2bb4c6498c1372b62e09e4c5d0680600e7c6e2e0fa6460025f1f3d83e3c0dd32991))
(k 8 12 0x34e546c9549143a65755006aa00c42ab8fe21bc2f2297cf05c2a8b8d6821220cbdd8b35b0b041b7c7bb87493044d6935b970de41911546b0d61b0d0b5b97378905c05c6e0c175d06c02821205d065c00b59be0105adc89667b2b89d170ea5d6c05c24443a0ec794958b9245dc3a058224f2eb6098122e910ca01a3e88b49d0406c2444916b08e262f48c79487b6802c5c1d83a60060e82932b84937002faf0db85c050025a1e060fa7226995c13006442e6e09d04ae02fb97e125d0c0b0abebc249837a611dd1707057923)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch844 : ClosedState 0 238 (0x220010c000000000000000000000000000, 0x5ffe90000000000000000000000000000) :=
(br 97
(br 107
(k 8 13 0x721b85e4409478e434048e5ec464a01e1b17390a4243706c5e4446bd88c940925d1a4a72bcf5d08127907952776708d5a0e88cb59fa08ce4129107d81a5f2bca1231b2bd421eaf903f21d31030f2023cdd881bb3104e869115878294b9596ebf251e412de409264e02368e077af018697dbd2e3780c972b06c5c24970051a2e6c919c82f8359d3e4e8d8f95e151d09bb2508391bc8882a5702e360d135dc440a7ca372e29275df0406d786f097f274a782028d4a69d071d65)
(br 149
(br 163
(k 6 8 0x18e07f65fb6c939228f168184e2207ebed90313c1d054b651b2af47c80fd12872654b2a40ef4af1fb640fd270fc0fedd6df97697ec0fdc70b)
(k 8 13 0x138394b1113c4f4b2ac4e36ca30c6cb25398818094b8582e97110179d1b650c69e279281132acd39260b0e444c349b28dec8fec8113881931385806328090196a942ef41100fdd10b271942327b2788ee234b274465a49cb9f906c50755a2c8fcb40c794b888de365641d9f1b02a9e960e81b2d5cd90639004962e1fb649725c2e360147872975622478968fbd1389600a3c967f8e160bfc2fbb8a4467e1dc537a27d900409c50151e9177ab0367))
(br 143
(k 7 10 0x3c9952c0b0199714911713a2e14206f2477e0078b1e3782f7e12f600c8c1481c883a0b5ec2b116f8f1bd95340b196ac6505eca3504470188e030911c77039117a2ff0ff1c17a1650f)
(br 101
(k 7 11 0x8e3606c5d3c05a589a471b590cab24f11c6c4f19567647f61e81b07269f8488da79ce3c8dacecfb84fbc9b93e8e1f89bb2b33602ce4120580e440d8580de59c12a38794b4789e4a171a09a16c64711c12d080fd1b0b390940b1b09284064700a17e80e842527f86c2e440bd3936064b650f)
(br 95
(k 6 10 0xf23906c242ca352c3c96e28638d17011abf707459979b46c189b46bb8a127a34e44687e542f2477e0e048099bab244127e0963c131af62ae6c6508ec843398d41)
(k 8 10 0x17f41c9a1be4093ccf9ce7f3617ce41205d8c07220393407f7940feabe47de59c1280be7173933c03e7911ceaf927dcfca1237e59e4e87f4cf739f80667b9c241fabe1e0082fda84059c3f6ca78bf65488064a32a84241f8ba38784aa1024f2223c8951e349f2bc2c3293ec164f82c3c1fa0267cbb671041123996efdeac1948e3fb2fd81e239947f64fb059f882c304416654b08c160fdd91b27))))))
(br 85
(br 132
(k 7 10 0x1d1deee2d6f0b6168ab781b2e223c8fe9d6f570f6076d04b4e7b03c6c980d83035345f17c1a96ee027c4838db6cb80e236cd3b061597d34670d1dbd02b4dbd2f43f934dfe2687f5b46c35078da3c826cc744caf314b3037b02ffa916e0317f8fecc3cc42786d3fb20ac3f24f07f663ace0067f8eb30f0d29)
(br 102
(k 8 12 0x1b2f5662ff13a0e890be43eaf2702ff0d06ef40bfcaf1bbd0f0fe88193036f42c8bfc070ad6d985e44a742ba24e59af43905e44970d04938783f4173ca4447091222ff312444f7a039ec7941938d0247904812792d6f24d521fe5064fb31724c3fc93c365cbd498e9f8ae07012de038bdc8722585e45dc091d036126500e68e18dbc81b85c1d36450427fb9c53839041e4d9b077a7078389d0740a95044b2b5a38607e8f8f2374d1b976d)
(br 92
(k 7 10 0x1ce1e578fdb24e468fc1f8a9049c4c0306c5cca20bc988408bfd9cc73f04f3383c0c4b9e4ff6978fb21a4081c398d93096567b1049c39104244c622b9fc279683c9802838822d4d7925c831713a0e82121345d2e41391b6d)
(k 8 13 0x3681c85db48d5c489183fb4d83e5ef4233b8bc6d4682e973f2d932cc8dbd2364c5f8dfe3616c9a45b5041f1684d79232241f8d06c1fa1e426418791cdf8f22fbd11b076d4100fdd117c984f0fedee4bcd8471a0b80c12394b87de80fbc91ab8fe570e41cc6872da2fb0701b3703e8c4a09293882034264c0717c1a1f9034824d6f24c14074183482f21041441451584819064124d82159724c1587834f6524109251d))))
(br 94
(br 107
(br 73
(k 6 9 0x13b2129e40bc88124ac65a128370bc89664ac6048124a3fbca2d092222acde4ef1580a8f45090302a2e0e8bcdc2f0365)
(k 8 12 0x8f823a0f33ebe298e8a65a5e3c87ece04c24f33e1a25e13090f02fee68878127e63b2158ce0f1897f40932a988e03916d0cabe03c14244882a34942b0ad9d1af23e0065a169f8f2170194c03af2ff978299be425f74f97fc7b9886c0d9fd131cff641b0c4df2f70127bd4b546f440497ec238d93ec11b53f354455d8480cbb1b0f28a0481da87f5b40b80411130904de41a09826f20d9f1e41309044346c2504c68fc082fb180cb40793ec3f07afa39943e0b40c450d83c7e8e65d93d4a63c8b32f092b19c1e1b91a1bd))
(k 8 11 0x24c2417b78146f790ac81029e84819260acb88102a280a064709250168da680220ad43e3612da0263e0bb684826bc87e12da07660340d2e4c8149af20d9ba0a368fe04bf0b8044993adb7e498b8dcc849e888ad04436cd4200f1117f988f207f47e6203fa2fb1f86d981e0798d09e81a01bdc983ceca68343f7a0fcc41101ac85f672c86c7c2b0740dec075bcc42d4bbca68220fd1cd43fb30f6d8f))
(br 100
(k 8 14 0x3d931dc030728a032d23a26fc239a80b685a3d49839049691cd1896d11a03ad02436a29c968da8e007a37e3680a3624949c0908e12892501d126504818e87a23a24ca0126a8e897b6d03a3dab4691268b2b6c9ad80d0fe827d1d9036ac8d2ac34ab026731a4e3e1e9a3b209ce6364c0d8f209bfd1102361886f44408defce872ee2d52672177a236f202da2227402da00ce41f3bc479d270b4d425ec032ba2489392309c2d328727989359307d2603fad16d0028d391f811187)
(br 107
(k 7 10 0x9a23e0847c111c5c224d64d7a0722158940d11cac0f25bf224221bd0a59e20782237a221d08b9c80d8b5ab13261685f42472843b1211c3f2d118686374fd0ab9388e07e43b1211cb11c3e5aa7c9c0dafad4039fa1bd79)
(k 7 14 0x7229711d42723cab81ab59304b0706805c5b50324e5c740acb815a1bd1812b4d5b4ec1691db72c7a9f85a1fa7a8604f5448725a6b263dead1a05a365ad6e8b685a49c4a84fef41c5091f044091c1ce4472847d5c0f8341e4fb2341e2f901f436b7a2845b7e07f122d9b0d1a3122db593272503a6fc0c1c1f1532d35e49309d96934b0559693173911))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch861 : ClosedState 0 238 (0x1020010c000000000000000000000000000, 0x25ffe90000000000000000000000000000) :=
(br 88
(br 114
(k 7 12 0x1f9270108a4e4a820458d27259343801276581a1b285245f4cd31264b1a69926d32707d8aa879f00ec645173704a4e290024e17d30930e25cb0f24ccd069240413a08a554498703755a115e360cf260e1a1603ec0ffee52cc51d2bc93b90749d3050058a4688e024e1247d5a2293aa88da124b5893319681e2ac6d088625470961a95006ad2607fc1e8da149d33b)
(br 138
(k 8 12 0xec0b4124c050ba08473b4981f927a093809c63b6597a9302fd01469d8383f137c6e70b0f32d26022f43c0771a0ad6349c94b53343c2f9590c9f4f078680d0785926278d250279f1f1f82a163610e240fcea854b927c9c760e02220e349011241473caaf40b1b668433b13d422e934e0e0d82f9a00b45250405f89969e66802920087e886e984724e997c5f9d13cbe0891c3cfc119f142c61110d1c931a285248e110187)
(k 8 13 0x1107fb14ec4579002760dbca1a942aa390ea74ff80beddd170161aa511c7445790043f550446c5f841d002826e5e8782c834745579e15282c485af0bca9415bc8e30f17154d620e9844ef55840fdb8d3873715ae10d09c4b6a23a84c23d6848fc30e562a4c24a2941f4c488022f420ba3c387e081a91244940286895238a023c23a561c24f3e708a4148791790041134c220f4e0d9524a1e078aa921a1142249a71437a014f0920e1105093a68d47871715)))
(br 97
(br 98
(br 155
(k 8 14 0x77953941d07e8151d01fd078fecf49f21a0027a1d090027a728202f560a39297041aa791cdfc78fe447d5bb9e9a2d500feefd58050fee88fe407f54273cab96b02bd156d091e2fe5ba0a5bab1d1e58a0117e5610c7f7065f9c8722eee5d93d4f1b2a0e0f507f41dde5446d082ec5508df1fc881bbe50fe83b58017454c5f8043fa0e3f9149eaa1b901fdd587f5dcf53420e073c03c34bfe2373c024fb950024fbab2068403fa8b427c93f6f70fede8ee292c83fdddb3fdc5b0f05615f583eec4f41a873e3407f67a070f20f3c0deb01c71f)
(k 7 13 0x73416c7c0f2a452d01d10207e8aac7515bfead0719c630f3063534cd18c8a010f206347e8414ec8414315c684e00ca87a382d5c8cd39770711a27cf0d95461cd1f01fa05f050760bb806ac29d90d11))
(k 8 12 0xe828392627411861c4532a68830281f64e60e588d00dcb2c4e6a1dc28525341c2c03ecf4530b411ca071765e091a2481e1a1602bb88d79c81ca48f86ecd1d07c0187164340e83f42b12cc84a0d8f238783a0fb270f2a5070ff722206a1ca1529e47ca413bf85f3d0347e95dc376689c5902c342fe0cf28fb03ed26bc7414a5148991fc19101d07e868490687f400a3447542d52ae4110b52476a4ee3e0dc2cb9111421fd1b8e8cfd0f7d43aee0e3970445238a9af491d08f82070e8922791c5fa011eb9eeb812577871715))
(br 94
(k 7 13 0x9a3a20935ac01870ac01037e608ce87812562e0d5be1e1343e1e440d9fc444d874782b681d8f088920d8721c41858882ba94183eee40347e7c0d0f21d7cb2088235208c1dc81f870b97f0b0f88e4828c1879115edd1d07c440e9a87e1c5c541f6183e3a6a802124d6b1fc7f0907c54440a63e9259050223e0f61034111f2b8f3b)
(k 8 10 0x612712405d789c6c1522269845b30f980b5bb706c145c00ef80e5789d6c2c1ee88d7be0be41080ef9381288a03a24e17120056c4e0089e4c6509e25ac010d89c2cd4dc270f64ce513d060e2248307272515e0a0686c5c1f275b0b27c0a093726a2ed602c6d72003037202d24b35e0a36a745cb905b7c8936e887c9c44e41d03e6a9aa34ad01490051a8e68a340312d66f839071f113b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch869 : ClosedState 0 238 (0x20010c000000000000000000000000000, 0x125ffe90000000000000000000000000000) :=
(br 139
(br 100
(k 8 11 0x1204af29a611ac22139e760989c2e3b0b66f1731297c21d88c5e44dc171d8aa2ea585c815e9dbc84235c482e44c4170c492ba2495e0707c85d0c1705d0c4307dad8492183ec17e8988607da9c5e1c3b1245c08e4cd44c41e68ba831305d0c9c04270464e5a119ae24932124c17cd0229b80e684c9c2c81058e668919388a584b0bf64c933b0220be73da4c5c00afc1104c2d2c5f65f81f217eb0868307cafd1c0b088bf4933b48307ce782fd1345272539)
(br 94
(k 7 11 0x21dbc012a8b82eb5935bc26b5a1ede442de3cbc8f911ba2e04dc8d6872f23c4b226a2474c0ec785d798826a59585e2482d5c0bc191230ad8a2aa1c5c628ac4d731e04c879faf21cbde48f016ba4ab347f4c40a483e430f222a129a72201fcd0844436e4b1e2a83a6bc5093b)
(br 88
(k 7 11 0x2744f90561ce10a89670db85d741c2b18a68960781e408045e841c20e2e2a5ac60ab040bf19744b2045f841d26445d0f607a70081f6866592824a181ebb4e2480896fc319684431668589fb93b4799f271dd0a584a002862197e569625a1eb0cfa74312a38430785b9ed13fd8cf4b12d084a9ec608e874e011421e4f25491739)
(k 8 11 0x569110ce607129c82bc882a3b09b9c524405e58172262488ab78161501cec0a8b65ff09741cede45c8a8761da282f142474210058c2879d9f5e622485d077911c220796849d90e5d1741d870900e17222a092c74e248092c12c1efc2041d2496c63d8cf17e89e9257f38392bb8014912c4731d38050c33f9ebc764a5a2598ccf25988c60100e57634b2b14ec692125ce1ecf259d3917))))
(br 97
(br 98
(k 7 11 0x67ca80326bd188c53b818692aa12843fa1e5e97a363124c50f3de802bd1b18840815dc0c221acf560f85fe56d08293d9317a7a1f5097ec0357a7a821420ef2392323c123a1ca3ddc3fa13f73e028248f04cf8461dbf9d1e71404f58089a8f00a2e72ef56922491c0614c782ec509cd)
(br 88
(k 7 12 0x49803c9af67eac2e8bb2c03056715eba176586e80efc1c074d054917552cb0f56edf8382802ee9e81d5f3f0e2fcfc2fe85242c0d248089f294155fe0b8933f435e10c0b6e01f73e21808b86e8287e45707d956f51685fb0b07bf00e221f85a852ee4ab49a1f2ce4170282ea95702e0e2ac102e5382b02d093c6efc1cbf1f804160fb259c98218b3f92d2ae940117070391)
(br 108
(k 6 9 0x49487462b28e6e43c9481fccf8caee126ad0e3b5e31596e4141e92acd1f29911264fd5fb891070f8359c952114ebf072ad7a3e12cff654e780a4beb0d4906a3e3d2e5ccee1d8717)
(k 8 12 0x10e5210e0b9f5e629e4cb720032acf1b19f3e1b87668b899269e806f66786c932b222e4140bcb1ec413b9e902050185c8805b90b80beeede2cf3d3dc899f966a1dc2687f50e3b962e9945c3d3d82e443b8a4f4f60b21c0dab1d05af3132c0283d780b07048220b05004ab43a4e7c210882dc802a489e067a01bd97a930b914119e1b24809dc3f01a5a1602bbd78635f8cf0e0fb18c0a31b3d381a6781524045f848827701efc148706b18d8652049ec60e6081dcc15f5914a163574b9d1739))))
(k 7 10 0x6d3b00c0326dbc880605328033b091d22493230122eda49ae421db81a960a048920d0d828b9c8cd006af7c816fb687cec44084d64c058687a07f4b21726720d64c10e88fcf437c88598811026e4141892436722e1bfbcdf3d5cc8b6ad85348b68db7a014c26223097729113c5c2101926920a727a13e73723c892720a1b8c4f13917007e23280eec8901913587)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch878 : ClosedState 0 238 (0x100280010c000000000000000000000000000, 0x7ffe10000000000000000000000000000) :=
(br 94
(br 97
(k 7 12 0x6e26474ac81170991d2b11cce2e370531d0bc08983ec27d082e40c18c845541110e3a170cf07e8ec18c89ecafa0ac4c8ee2a7fcc511cad1fe438577e4d87d48c6191701f6dd1fd323b06360b9024f10617bf5287f7327a328447ca50b95c2060d7d2efe160df5264c1bf88e07f70633323aa2137bb521985a7a9e60b651c2b572cc1d6e97e197f37e82a5fb528167bef8103)
(br 107
(k 7 9 0x17fc7fb23e9a2b34505d5411131f05bb24ca047cd4508d5ec651451c065e6188e4d03730333209b9e049a2ad7c810fe6ecd1c74cc3bea41fa689151c15bfb65341705a970ea9a28062d14c749d171339c17fa2836531335810b)
(br 92
(k 6 9 0x136bc3e86d141b1309a060ac670fec4db5457c3b558105fe9d05c3b04e76a664018a803512d05dee04a906c5c0f1681a793a2745f0c1b134d3d)
(br 82
(k 7 14 0x8ebe0bfecc2760d52fe2bd4d342c17a3935326a06d3c2d4d06664f404fdc5fe3f17dce0c82c5a2637022684d5f330bfa0cca24d2fe89873999449a363f5f81103ee3fb301fa812ac8a8e4d353d44dc906481152d3d030afd5f4080622c0d99020ccc9ebe807f7323264d0801a88a89b3a5a7a2689a06193355)
(k 7 13 0xbeb31e8b33308a130a963171f40d7e05b4098befb023e2ecbe2ff0b05fef717c5afa0789e2fb064bfa131b3d02c0b13598990f30c265a7a39c6cd4a90f49d0b5fe82d3d059ff436a38da5a198ff21702be7ea22ccf5422b8c82d3d19818198100ccc26d08064d2d3dc355)))))
(br 100
(k 7 14 0x24c97276992e1609c6a0b07dc381609ae62704c7ccc4d0b1e8886e3d1cc62529365c2d6c05d284fbf3785c325aab194162f8c8fe98d81723fe741132cfa14218f8cbe8a10cc186a08cbb5c5d546f0644d0b1a71b5605864d59c9f4282e5c0454a1f13272649e7bae42864160e4b54a4d064167fd17f8197f268bf405a688a19399b4351)
(br 97
(br 136
(k 6 9 0xc113c76ac02c5dcc220586476040b044ca0fec64bf61db04191d37e8f8391105c72e63b05476530c8e9689e75d089e056506636510ba5)
(br 142
(k 6 11 0x3a168571f0077e01b786604030c96bf8037b00c99191d27446ad9c112b8750c3d07f4e969393a3e220648f0e378fec0fe604192d031d15)
(k 8 12 0xa51d82a039cc1f2218c42a3f914d3a088af280fec9ec64093c0c54b47407d8443b01f7061d81968473150a062a3ade0c73ae6759ca2d6301b394a5fc080327e9d6365a622e1cc573f8f8182fd396085c05d06ce3f720a8c48105c7d9e740690c620693306ce06e1c4cb9c18ac08064320483996710f8a833940c547c747d0d82fd2f818721719c0efc03054761c0fece2fd030d08e0fedbfa3a0740d0c054fe3b02cb67832d19)))
(br 85
(k 7 11 0xeb78652e274b5021f268b817e9ae391703464b40a7ca9a662b42ff3385498e8183a1888307d93a37ae2e0f806832d194bad8221cccd3a2e190c4a604e04cc6a3a08866372f0e2b8b657102ae6ace0b444e916ab8ae6a134444d1cabf2a19265b0d49d1c96abeb85a932d89d81119751)
(k 7 10 0xe8b4cc066de7e054cf14740c22832264e089ead8571f550816d3b2b81689938f64c528bcfc571f3144f23ce84f23819f8e99a8832179023a76288ca190655447510bc2d4d2048e2a063a6602e51992393847659699813330681d1551811185)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch889 : ClosedState 0 238 (0x280010c000000000000000000000000000, 0x10007ffe10000000000000000000000000000) :=
(br 138
(br 154
(k 8 12 0xce2380c040d80dccd334cd4571f58c112d80c15cd9c15c7c64930582808d31b037a6457d19d82059e80cb8bf40534c7d2308da6ce6982f92301ab1040048aa203432335154134b01823034309a96ce08da62f90cc7f6198580b98010b16ca28b2fc60ce140895604662aa1cd48c0f07d8c318f8885591d28ae3e060cdcd974c4b80a977fd9fe49701c07440088b4c8187a121c2240839985f38e75106e163d5b08a1b1f55d7)
(br 149
(k 8 12 0x735b0b016e60560cb74c18f4cb42209aae9619dae96432d0b511a6698be5d30200c022fd1ccae963e0888651018042c4300a0c2fdd30370b5bd72d19081154329403ad058514338c2fd032dbf0038117e9060bf40cb4646982f90127d0eac8508b4dcdae0880ff01a0cb4552c8c078060c5609e242200859952c25a797ee1011901c220882d340ba50504e8a1907c450d046985163232d16e2469808c90ad3067c83fc145673a18f888430f8884fa5d30ac814351017ed2a074c7a45010b97)
(k 7 12 0x419f4b27e5c25a28bf4b03510aea22b9382fd1105a16b613a085a259067c0be482e60054e4bcf97054b45fba6321050c8710d04e702c4706966e38d0c672195a88d331a783ed505451672d1321ca228c1a18cc68fa105f46e0cf4c07e496e6829e20882b641886168ad3e9898cb28860820e01d0447c68e020c6454b230026682fa25ce74b2320c86088b6110b4b41374d)))
(br 134
(br 147
(k 6 9 0x5c060e6063a660b8ae868215c0c01af87e1db33300c97153d2902b8a188c5c197097062a9e25c145c19e08550c31a885c154b03d3)
(k 8 12 0x398e82c340316e064351014450663ad337c81b78a2114c5ae2b816bf07b702818ba3814b78689a1509a05999882a32360a4c41a06220649c193d0f50401988061b170c85ad85bd70a852208387e44d6f0565c0b80c2d5d4418b7944b725c141c314bad82e035705ca7190334f2f821449f4b0d07f17edb8c8ae9a786f8514ede525b80abe190a40c441ea092e16b60826a971485c38570296c1f605e44be362b96cc50c8a83255cb8a7069c0badddcb7378e8fe572903d337))
(br 148
(k 7 11 0x574e9c025103ade1ff4c5fa067085453e99453c5b107c25a6f1a2b80193ab803111504e3dd73047a16b60b6dc734bad82e035705c3a97c1384e13b1440fec77841fe0bf53f6e16818ae9a78f83a0ecb9861d73017d3e15710c8e709b83fd0de3bc20ea8a78a8bfc91189ea10ffdcc515f83a324747fe2787e5dedefe5f85a35231023a0e96b78a87dd3570329)
(br 142
(br 162
(k 7 10 0xac6591be82bc091dbc11a38beae86520c653e62185ec68e2e1141fef3c095c67cb0d05ba6230ae2fd34d2c2c5711d287a2985996ab0a91978b63f8545f8fec1f4cd31fc2d5c7c16df81d1517b795ca53c228afca16f86ae6a1632c0243ab0f4666205b2cae3d41c02766a462bc5e161785a7e2be1874cc23136013fcadc465a7a08c5c6f5f0fd865a1d81294d)
(k 7 11 0x29572d9ce1496a681a171bc29634d1115c216079c5a9a15450a5a61342a461e94a2857e301feb71bea454234d1132c0aea416f1dbbf9c62eae13a0e963ff1a5d6c228f4a4459711405342d3c1a80876561710c290a45f8d5cb6235bc2f14a18a85600b19c6de149c6de001d10b41070b7c30385ab95e0723434d47))
(k 7 11 0x2e6f87290e3010a446062e8e69a1c6f15c68014114a68aa5b15cb64d630051c4394818b9b8966998829030106caa1358c043b11818ba784d311a69620dc27ad30104554340b02f1405ad8b82a520e7c555a10cc46296322807dc38042d34dc450528b0618222890d304a414b1915371461a689a8a11177d97)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch898 : ClosedState 0 238 (0x80010c002000000000000000000000000, 0x27ffe10000000000000000000000000000) :=
(br 139
(br 98
(k 7 10 0x409821c838f823810fe828848e96881eb67902be3711e611bb18c292034203a12ed8113882308247f3c392e868c8008deac9c15038240a8247f3e044408cdf4e32091be3c1fd8bfaa55147)
(br 138
(k 8 13 0x2d5120902460691c02288230d4b00ee8b8ba10e9ca21cc2aba0f21a5868234708d2e020fb33c514710c232ba5868e3490117032e60a8d55c25b9b182425c09189dc89e0f33c5c0f12c56431cc3e7c33a58b8692e1720c234bb083ecdc2391a5c2b12d2f07da1701032417f0642e10a5b98d44c9c0c9382dda0b42ced04c08982d27059b82e6aa8a387312c8f546ec10dcb)
(k 8 12 0x1163c1247975944c0d05e581bdb85c885d30db8ba61154a207d84c195629c11901226cf00805d573c24a747190dd174889f3c8e013735047515701ca2608cae81b8bea90f82c2461b8b6075441d74233572d22096e623d54c8bb0806807b49d22399ec3b971e11c74478f01783cf5508a8e2382c4d4426145f03b1e1a47002471d07d823a141931811d064a3925b8cb4a0247c8f04c08edc89846c19115)))
(br 145
(br 144
(k 8 12 0x30407d92e3b063398452060e61dc95cb2c64d4290c814cf7d4883e1db9150c98129294f4110b0299da923cfb0614818195d1773375960a60c2f72f605834b30bae597023b0a0b839cea94811d7d2fd86725c339e1b7d144032900d821d191307414056b80ace0cb08cff3158ce32522f9255a072ccc05feab50c08e89dad5082252148333b027a01984018680619330519e5fb811f3b)
(k 8 11 0x661510267bab90835d018c8baa200cee3d142e90b1f720aa15f40a5cc5fb330a22b7286420ec7c0381006263b290ed8441dc90b961e8063e771e1a0ce62ba0c4673700f3d76442115c0c210f8ae52ba3218902099dd73331a908763e32c22e308c2033100a6e6a659843d398756c7300c763e145707414038e8a40c0645c0b92065cf2d842900c763ccc4b82ae522065cc333d18f9e331f7d1565))
(br 136
(br 149
(k 7 13 0xdc9e390669e0cd3ce45fa03ce49e8f83066151f109940b308930665a51948519f0906324e1183aa515b90510aca1981647f8c2c0e588511b081e452159c3301391719e2943fe01053311865205273c2112694161437f09841d60e288a05831504249f1228cf4501506434901397d2043e31c7d020fa043fa006943f5a9214e3e72091907c44150483e72612d3b)
(k 8 13 0x308456f1da338349090663633ced0a2499848cf3b4299e66fa2e1d81ff1519a7aa819d082d8c8a2fccc1e0ec381996b19149203ec2e9424229aa14c1152943ac1336521c3fe9cccca4270587a271ce2ee60b332137061cf3b0324fb059986e0382833496106692720660afa0cb08cf308c91403b8c0a7692723e2e0cdf47d15478191761291f4c2831f461370cc16943e99e085c73be9060b27392101))
(br 142
(br 149
(k 8 12 0x182612019f4c4460b401072b8181f1e0f43d840e959961e126601c0c236101e3c0f0ce32eb1d098513a2585e041c41092e4660fceab9ae3eb2c26179d1ae4e665a559ac6b1f4f117ab81233915c2580c1fc616c18960f21cae5a1d9f27072034b078936c9e87c33272d08e032d032eb8116848e89862397d150bfa148fec168aa3c737e47984734a01c8c3e08eb6947f2901cb40c6b35c75c08a8a474390c8c26b0f1f093b)
(br 157
(k 7 10 0x721933078612e8780662119da03430d647c624886077e7200c1cae2b9c8f8b9727d0b48f0a8e8033b35453c43a0f4f15c5ca43323cba39b9142f61f0b4f5f40327c882d33428d49c391721)
(br 141
(k 6 9 0x461e01db8234308d8ce41565057171df18320f031ac6f1d15290546a850159f27332127c361305d141d1508b02074ec2e13292b06c834502c151d9f19076152d0ee949b290f09)
(k 8 13 0x6239328240c6364539171742e1c9e23236067c46692120a93e669eaa358d63e06a133e0123fb0259cd44f314500937cc2f682f91f43beb0fe8d623c70e4126a1098f8c086510e38430a35270243f87424722798a988c6107426142c4978a7c1c8187c5c4f2901c5a424781ebaca4f85aa52947fe2fd0b54a2ff0843e07c3e967427db5c1093876cc173602d67e21680fd1d9f81093313))))
(br 115
(k 7 13 0xc2118197e470377eaa04723bf0708dec822485a066602720a80c08c0c0b4b170674fa58c8670119d2c338bfdd688fec8c0c5e04e4341b9548e2e0662e194706c08154884c76de138ec641b2a8b968497218406263b184575d171904c7617090069e0915c5e44a4091bd840b19988ba61048c815290cdbc2e8e02bb4154f0669c17030d65)
(k 8 13 0x87213e96720bf40e04341cc544c1a0c25ae61d37651cc6e9fc27ccc9ce5cc3fb08e5ecb40020fd7339b91fc273977210062a488ec9917612902f72088727f6eb9861171c9fdecb417019485a298b56c08f3e0633c19bf4d6fe0986cab323a121c85c7604b541a21984dd946718473aa1c802c27a0cc762620d9cc2aa123e1854c04b0ade742b9a8b85b830240ff5bb0bf87d0fc8243f8fe5de0a5713a4eb9106059ddd73392141))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch911 : ClosedState 0 238 (0x80010c000000000000000000000000000, 0x27ffe10002000000000000000000000000) :=
(br 115
(br 93
(k 7 12 0x123ebe17d952c441908c131b94b582e098680abe0770207a398a0abe123a0603a120994b781d2f1061e05091221f8994b2afc789ee701e9f090b9aa9cd14d8129e26056065e0521f138f04c6f2f03650563e3dc5fe1b0acfcbc677583c567612308245d7ce70ec5f4e5f1840f09130d51006a270948a21ec88a4512f4f15a721a1386404edc56aea2391701)
(k 8 12 0x742edab6289d904598d4b5022f9311a0da70a3a228868a31a26018051e8b0a078dd4e0b8222d43e531ecb9e052851f2ffdd83f292dc086117013d10a2e1488ade190b4522e0621452df1e1480857352144d4425e24050b9cad8261c8b818044289a886858192b812763e235ae140cad90405c1206451ad82323e760e4c23e2f044321cd28bc345db0c681f6b02e5a22130a4e0d63e2f851050a12174c28f04c28510915293d55))
(br 103
(br 145
(br 93
(k 7 10 0xdeca33c36de1206075bc460a80f42c71f7d05c6f0fb283e12220b8de1873c0a3e12aa25c0f291f0cb0d1d14db82f2d148092dd9414fa3adf1e1f4a4232f0691eca2e9845c9711a693e0da7cac1fcf87840aac76bc1d2feb0951)
(br 85
(k 7 12 0xc56e0604a892eb78f17232dbad96e6f8f3ac1e0841f6eb5bdd8eb0d6751032b718819440198a5e3c5f62ff0ba0930a5c614b07c0d6c2e9841226450259d44491245f71f5a268234d6fc8128a025449b0202ec2095b478f809071be3c451eedc7b1f28ad908d88f0d23e34234d0ba0e569b56c838f2101)
(k 7 12 0x15d9482f115ec8111a105cca2044425b72c01aabb429451ec7c5b2115423ed16c7f1c23288063e2aa2886ec4d137b431c0d3461171f0b64fb2bf484040e9d88cb708542a2169f85a3a53020240c7b5b18544090caa83b298f0d3d)))
(br 105
(k 8 12 0xc2d8f761112d091721d0e4b445945b0463cfa0de225a121f435941f474cc0b1f625ac469b2e23839232eced472f1711c24476500b811316fee2ac3fe0f6fc9420bedbb08d1d342e846865e651ac469a11dac2514328469c1932b38ab7293cf8a56b0f09c656b451ac4e161aa20c2512308a5786c08720903584b415975145d0bdd8f66e5786d588938b65781c5e0bfe04442c39096e6094bad812195525c3b1e64823d289f548c0e09516b8d)
(br 137
(k 8 11 0x22adeec390d09b6e39010c26b1f1093200b59be01612919124370be7821f7bb0533e1a0ed846e032e1496e26884048ea21099e05d8404b547291901292370df3c611b808891d35ddc69a8121b8c611f5ddb085d0a987ac01390434a1708d36dd44049863461358f96601da88f9054c36616dabd908c85da691861048f86fb33955f7642232e4e0247c009680639e52120c06048e85ca411a693e1a1786f9131867c24615b8e45d4421014fa1a579f44e12014dc0202a4a68495d848e61161179733)
(k 8 13 0xca5d6c976b1ac0d1e0c2262ff04c9c1701e1226d6a20516767f898a2193d0123c81108c82f451a90221135102317c80a3c0184a341fc4504d17b211900fbb5ae88fe1535857c8fec16b5ad0fe866b0ae8a28724d00984fe1502dac4c8d22884d5449d1c130682111085f4dc21148081e93c787afa089a20d10be9b82721068fa274d1845c065c10f469c6a16ba26f9408844c9f1f44f661f43fe0c82e7cf401d983d3e5987fc16261a738812fe82f5a260b9a8af905c7c1a213d015133))))
(br 100
(br 93
(k 7 12 0x4fd82aa84237e24420b4d00d0b83829340b4488422c2249c8f80809550583c21384ba0bb08d63f939aa22723e02320655416027366a0986878ba0bb08430b8f884e4e3338220b3d10a680a884d3443e12223087612aa033567e0c8174409328ac7384828647df4610162ff00a68762b09515f)
(k 8 14 0x11ad61c96a09191f0322e292106aa20d54439018d035191f01232378d552706419450dca2308c808195d0ec240249a8a7e1f638ca26827b46504a28763e21dfcf02265df0ca09df450d4843b1fbb0c22e24a68086131174c31223154a2761abe7a10e6b1339174723204ce40423009135309a275e72a205c044396c846457cf8722e0846421391351471130e246256c31515f0b))
(br 94
(br 139
(k 5 7 0x61151b862b0f8b3c641301351194723d7c87370b)
(br 142
(k 8 12 0x474519032027688c5626b758e048343cec97007a2221d00317dc08041a7e6210812ca07e40c3a16994fc0d008263b8111155f3d0c2462288c131a958571319472bc4d23024ac0bb09222f0061d81af8f315f0b026162ccfc6a0f9667e1a1e1f83e3f132a9860b40cfcf405a690c47018b9a808109a82e1c153dcc40b68836011f0fc300309f53245e160577c3107e8968e80d0b02c5ac62b88d924085847ea1889b6e5a0603d0c0f094716a1e15653f5f33)
(k 6 8 0x19e1d18444151dc78761500161191b9aaa88f5f0b06119550549a35a1d851e0243a3c657d5f33)))
(k 5 6 0x9b265f09a76aa0045c1a02e1d34cc1cc691a0b4dcb)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch925 : ClosedState 0 238 (0x1000010c000000000000000000000000000, 0xfffe10000000000000000000000000000) :=
(br 94
(br 133
(k 8 12 0xb0f00b07fa29d603fd14a771b186b7811f31da182a530310693e4141fe00d27c858a81aa74a26414312cc34540d01eb5310682a98e8310682a6f08114c41fe00516a69404aa84feb0deb507fa298894745518a6e28a61111c161121c16470883fdfc113b374739536a8f3211d4c22fe3a561b50e0d27c36158359c5fa408861bd616068563b431106d6a67078550ac34bfa3fb1327b7e057427a5ab6e7a1c5315834151b0b4579)
(k 8 12 0x2381e155f0555434cc434be2c925542cc75640eac95a382855068a80d269e414c6e4034a79e709e414cc0d01bc279051248f9f0a52855e11d3c8a83d0142807fd583526124754f4cc5f41085fd453102b450ad1d52a2989986866115e4a20f2a9452d10998a2790b315f021330518aab48c22b0f7bc31155840d2395bb80a91c743e66156846b1547d248fa6a611aff2a01a51777fd3113b))
(br 97
(br 98
(k 7 11 0x3e8f8334f4d45551892a1d8da11269a550b9076b0560f2a418e8f56320c340d5dbd542563f1a921dc343e951aa3e3547c43770aee41e344406a360423435ac46c18ed29340741e144183c689a150b2cf4307779547)
(k 8 11 0x234690d3907d2afe06d295e350e45409c34e475188e535dc0342dd409f3c2610d15a55b0cc313abc80b16c28cdfc0699d2847211aa56438d11c6aa9c69d434e5cc850a807850afa80504ba855e40946a55fc355dc752d5c8681a5c8aabe34e44411d34051586d7815a291c347d12415354c55934c44d551a4fa1a660c4810d14d34b313c6e581a24a9be81a248f88f2a4d0585214ab498145141a98ac24530882c34310681aa69aea06249330789255832884a340891a5ad223829062351785f40b750d151d))
(br 91
(k 8 12 0x213104d49014689a6396054b7859507512660aa14852dcec855787fd0f39950e61139cb8d32c1d5285988683b4349a1c33004172a36198731a9202c66421e8cd34c40adb886720290a33b7b5086721e82d44c4357c790260c951091a088b434422a529ddb808a26fc15e15286822121649c850d19908286662aa2a85a8917e7a22074b416139cabf3b49c48f22b13ccf6e03fd26eb8311812243d0ba50d00ab18e9680d83474b54a160753b024e96888481a0683973632d0e61a162acc43d0d894d75)
(br 103
(br 89
(k 7 10 0x5506ce88e3a2f842495523e48d710aa91a8e4e44804490daf8868e134148326e7aa870c4f2822491f3794435f40593a8ee61dfd48d16bf8b78d9d1111a220ae358c8d490156e4695a38ee58be0d004be0896f121b1a109255410f944d9d070561584956860e3a0b7e52c83a18b7434d77473b)
(k 7 12 0x969cbeea088ed546b124cc166597c441102c22ea24845547c341fd3a66e60708ffd4cb4cc741d3b0743e1d57c4e93aa93b965a22120aa4e068b70d27cb11044ee3422555ac7d2481647248e87b126608f3a23bbb69da681a1982d7c8e0f9673a335521))
(k 6 10 0x4384ec3888f97b4a1a2759d0e1f079151e5073a220a8e96a942406c38596d439e44f6ca1c36f53431033214a82843337d5f2f4668d062163321472a97a499061f110975d7)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch933 : ClosedState 0 238 (0x40000010c000000000000000000000000000, 0x10fffe10000000000000000000000000000) :=
(br 133
(br 144
(br 161
(k 8 11 0x1265704e5a1f1117a3a031365ecf8ea382a23a60190600b1802065a13b020e968a88b481eafd482fb1d497a8719c9edb5a8a0b43b02318de631fd863a9af5f9e888562a474815f634703f9728e9a427eafc1feb1823e6be0ce455ff32d03290874a0a57fcc54d2a3ecc5418675f639d0de63016b83b7a019524d63295301ede7f0185b06168e8a8ce47d853296920c3c5e97a0453291d2b0b)
(k 7 10 0x9a0ebbc7fa24c369e0da6c4ff01f320c061d150063f9379d87aad2b4d469b9d4e4c3500639d4d14d4a61c1139d1ccb01f3ce062a4bc14d49aa28d85e2903645473940c2f0b1dbd2b0521e0a4b51469428be52060aeac85431a40403418a8033d29110d2369f004a97198ca42a1e0543c8fb1061d2f2b670b0d))
(br 149
(k 8 12 0xbe3795da4bf3180f296f0eed21a5bcae535a065f8025bbfaf58ce333854bf0309d27d80b1b48de01fe4e94ea5bd8c29b182ade06525a5f82d7f04357276fcde3e2a00efc436305486df57a61c6036f3118c436fab1bc55a4030067a2d63007025780cf5bca444168bf4be1d0c49e0e8fef64168da7e1c1529cc40ad384d3da401758830122f18af431bc569e34a9278156f39d8c0c16bf85453c61e04d2d064320c0e07e49e5e8560cb6fc2f4b60c3ac605aaff0fc96e034f57670b)
(br 139
(k 6 9 0x17ad32dc2cbd7d02ab75ea186367131c6de620213a16ae17ace2fb38c445eb3a29c68ede0a61c2f05e0e3b7a5d84ebd6713632b)
(k 8 12 0xde4b429bc8ad5c01aa433af83fcc407f83b5256de0763a1dbbafc1cb9570ac76de00fbc7900c06dcb4b717c0c0ec7f2ef07fb78f22f8ac0d5c3f8541fe0abc8c6063c806dcb4a50c05de82d0b5089c0bbd1b17b7e01ab8990601ab80353062130b46d7edc777e00cc5bcbc0c426077e01ab81b1883fc1b036f294f1e4c5130441c259a48734af898629e00cb406fc2f4676d13010d2ee5e8395b181b1d178116710c11311fef7814a2844c6741300cc4ec2382ddc0b2f1fc6229112b6f4d))))
(br 115
(k 7 13 0x1585e624684f6546884c446884ca637a2607614624283b1a4698e98134304c92fa278a4426266020cc3c5b979884295151c815429b421313d2142b2a18de8130304c843949334f09241bac4c5431a4866261e120a4ccbd85092133d4a8a81301df806de62cabe0862a39024ae4c1795de9a669cf9f45e92024092b3302c2127151347)
(br 103
(k 8 11 0x24c680e6f3100e95dec685e26e598dd821b1afc339581ec6129202ef4bd65a4c68bf07115bcc40433c181ec60cf0643bf03c3ac60e5d8d21deb2543dbc5f839364b22b7988682f05e21bf071dace07db798af91a7d05e861f47453914746a5e577a2681ca183df81fe8be0fef436308a56de0d4ac41b8e543c246c17b26fc1c8761d8e83a1b186a768e9dabe2195895430f6f12bd60e9ee01352b2543c25241bc8a56b71d1964e950f0d47)
(br 97
(br 143
(k 7 11 0x3b8fa29898e9ec01bb89a09b28e838ba4b09aee268e818f63b04c741c00835a522248041b9612c290353074062a265b7e1154c57948a74a648a6152d1d07f8452100445138d2ec8a1b5248819de2b00daf1d9d4d02203290af111ebba69db785aa50a5ac2927485ec4ec6884b92932c9d912d0b57)
(k 7 10 0xa1088578d55c6b1aaf58c4c072bd5c21d59fcb434e42452404650e5242207858a62b1d130eed21c8ed2c6f0f0866f2d1d0d1504e26149580e09b8d1d092b0349a00ca812521e7610ddc430703486ae21969c8d603c4c2c1dcabb81a070fa1a5a124ec5313091d01a132d0e92a650f271547))
(k 8 12 0xaf2bcc41d1519c42af1d85654af15caf2d39cb05415848091b0244d7ccd7a0e86f15955ec681db78af6e2a098545b8d854093b950ec492846c1a5e219bcc626661e0e816950f076122486dbcd4ad1c15006d2375a404cc0589de809d49e52c9113c4f1415430663fdb483a3313035f11426228134501330042f1da2de81d00cbccc9d00d4c2a163392c07faa44d221d83ecf57dbc50af84501808d23bc0cbd7ccc2fbd573129)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch943 : ClosedState 0 238 (0x10c000400000000000000000000000, 0x410fffe10000000000000000000000000000) :=
(br 133
(br 162
(br 160
(k 7 10 0x17c252f89a0f4384c889e19d3d7cab0cd3d647b19a1c25541513c8a3fd13c6b8ff51447ccd99837c848d25f45873bcef16db814769a17fb5364f17fa2ccfd0e6a8a1e620ec741d8e82d1d06c62be7e3fb164630e01fe2fff881fcfa956d959d68e8a6152d9b07a5a59858a71b01fe9e1cccfaeb5a4b36985e933d0f0d)
(br 184
(k 6 9 0x435f17cc4f23b86857dbf837fbb8225e760fe454947f728765e354357f30dea5e8a4d530914c53e301b6e1517c620d3ca9a2ab8f25f16a0d7fb70c32f4d5307a620d152d)
(br 190
(k 7 11 0xef091fd5c6184894096ae6c1d6d2b5a44d7a9fe1e7f63f90252f1fc80d2504f795c3fcb544def7307c8534d1e41aae1349fa1fe8547b26f992656121edfc3a4bca0547f2d50fea4df30902f86cf7bfd40f7bc5fea7fb7252d)
(k 8 11 0x1e514c63c8c473bca28629e0a39cb42a067ce3fd452539412f3968c65292f794c0f438a83fd549ce0f9050903ab221af8ef07c868560d295ea4fd5709ebe03f9c0f33af86b19de1644f5f1a41156af86f7bb8b22790d7c5f079a4347f20a01bde0f90bc7f23f877942f17fa0d7d47f20bfd3df5569bfdfc4f07a1d6a2f9a437bddc55837bc0356a7bde03e4bfd2ff50667f91d17f22d55f6bfd7f2d25b7))))
(br 166
(k 8 13 0xfa27fc756e4d17c4d093c82dab250bf4a12824741584a6b1d08255f264d436c08f474f12a4314d3cb484a07f3325372848e82684ec81309b53500ff6f2d41226255fad04cfa2a41fea6b79882621d4934244a097849af25a8a0790ebe0261b1584d4ce8621eaf819f7d484d28435f1bc4a623d8136d33091d0241d21cb41fc2f21cde4395ccac1353094d0b1e40257f23a3fd02a9db3dd0942d30c273a13521f4f25f04c086d133d4d11)
(br 178
(k 7 10 0x9a239de2c836be0d734d4301d0d0b0c51c48ac9221b5f11cc41e8886a6b7806d6bd5141603f91db54707ab557d96928254513a7f311a43a1a16188cee30d1101e4daf21c1e0746ae69bc612daa39585a0d15c5abf067570b0d014ae8b521685b7e0142c34570289515fc2502cd23f9aab83f972b9857d9286d7fbf2de179)
(br 146
(k 6 8 0x1341a020487f089a24c27cc76154315c678781a119f01e873545092b14c535714cb486044ec940f04c1e3f905bf)
(k 8 11 0x2a6947612250ae2d43004012a8b28603d4c3474240a8e83f93b2517e82a5303fc16a9856945982d422d15024aa07988161aa63a39c1a91319681534310683f9a1239db788d068e809069e888a17d0163a1ac609a876731068708ea3fc0fc81f69a394748735a909450d4a70253474457687a391a049a835571a61e35a97f05e4a761cc99094ff9ea0442666a427c4ffd984f29bc0b2d51c7f2fe3a178a60aef1a60fd468a66a12598f469ad0248e6ae69a2fd2b)))))
(br 139
(k 7 10 0xbd0122691d32f42f34aa9a85f0b04f4ebc5d245344d3ea474c08e56fa3ab7950bef61403ade489a6dc342c1d075f4b79134ca804c3c6f0d1daf0ae6fb7b92945702cb6de474c54158222123db928242384654e50ede9ea4707f34211d36f3b)
(br 115
(k 8 11 0x2ccaf130f47122113d5f2ccf69d03d1d7a5985f7a59842f7a6a605af424f4c3d1caa499eda6bd2d5957ebcc46d244c463af805545f950f69231006f6aba604abe3e0eae8cb6b7b0a34d1c7b550ada53fa06541f045ecf57c5403cde62264a892fa3c8efd17d812210bcd28b5209a19880802598785e136f471e4493146c7d0fc4d1402a484d96a41884d3c17988f6f51345122624889b2d983a3d80b574af5435f33)
(k 8 12 0xdbd2f4c4bd4aa38962d0ea54d9bd1a459d79a474ccf55689a5a179a594b321355501522af1545449239d8068fe5de0a03ecef3982dc80722094116f3d3b3103a86790764a17a442477bb82818ca2d00af2178140dcd2c790bc253b0bf60a077e5e87dcf124420aaa0298e29524d309949109a62762985577ef05036f066aabd0f47fb6d05e62ce0ca627a950f00d3d199880d3d19aa9081a334a81a335569b7855f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch954 : ClosedState 0 238 (0x10c000000000000000000000000000, 0x410fffe10000400000000000000000000000) :=
(br 82
(br 133
(br 160
(br 114
(k 5 7 0x128d06de831cb6906c0b0d0ccc42d0342ef6140491c4c08d5af4342bcac44b70331d3)
(k 8 13 0xe10940d54189e862060f55e3f92dd125a865e1287c1febd926150784a3e0abdf081e5612abccf071a218bc57f6802bd3d0fa5a2b0614c2374cd2c62a5a8905bc63d0bebc46968a85f08e12d0569401214c57a5e061a1981149fe660f31098768603c2c37842f05fa2202d1fe02cbea5140f472b01e62028ec4fd054760ff09fb521a06284223e01844b97311c060b5381324e615a50530b1fc8222f4ac2f24bcd74e81f95300ff77f8aa1b77c8261f9152d8309))
(br 166
(k 7 10 0x7224945f01cbd3c1ec553fe2b07e4596305b5e5ea4c1c7b1524c236a4b1a1683131e9838aa5f3e8c5cd3472b4815337a818578fe44de5d3a1054afb110da318114cbc132f4ad342c18af614732b436633a11f602bd18a98d2d3166271333152d09)
(k 8 13 0x2241ce606c181645016730d632b3c809af8c53c9a16a5a0f39d9d8c39d9c2c14340c310e705314d0d3ad2ff5345e0fe4e649b4c1c9fa2d4b58c340f8164707e535cc06a6b19585af211cbc9a0a83c340d2d39c3b1b498340d49828b5592f8358c1c18c6862474d34cd21ae686384e12d02e9434698ee94e34309307a7114356bc31a01c1f20356b9207772842219858fe4330cd7b0a892d2f25b7)))
(br 115
(k 8 12 0x2199ca80be8c4aa15c6809a78180624c0c15957c238c404428ccb4bd11cccbc5595592fcee851e53c1997a1821998990a0acabe0544e36dc4f066beca1f4872a0ac69280abeca82b1a0177595cc1974ee4428ce54cafa256142ffd57cccbc1c4aaf44c3e99809544a8784a13055f09c504ae48280955194f68e4e2f954bc4a95bec291a3eca8a82f5d3d988260ac05f4098482b092f47126ca027061352048cf0509b2d982ab7435f336f)
(br 139
(k 8 13 0xc515ca8a8150d2bf2cc42ec650dafcb02b45249954c2edbd96bc4c071bbc20495b78afc90948e0f6e7603494098f8811fc97269579686b7833ec8627cb786958fa2989e28ae981a83329068606958950d2a8ec3115e580d2b7d11fe07f8d30d07b3c29e598f081a0f67c197a698695f6b7855ed0d3cfbd2abe82b952a96663978a1281c5518825e305b2b6a1b9625434aa039d825e72a8c4129bf8d6a1b967fb0ac5509c16cb6986b78cfb2ac3fc22d09d34bd2f25edb785)
(br 103
(k 8 11 0x1389203964a806f4334a86695b70d0454dcb0cb661a62268d6ca39f84062b9517a5e5ea68cb6d95b7471e400b9fac6205030050de132b782fbd13407140bc5b361a2fc0c06f6b7b28039f00f2c0a9b6eaa035e4432697e050d030c67303062e70305650872a4d049542f1d80ff0c4bf60a06299a40f90c7b40317ec1595bc1b4fb9f2abd2f5544d1798e284a17a785598af4bc6907caa18a634d592a691b4d13c0bcb58ce70d8281831ed06c15bd942d4b4ff6598787eab670db75f)
(k 5 7 0xaa3b024690d150ab34db99603829a71534558280daf696531)))))
(br 160
(br 115
(k 7 11 0x9500c2f32bfa947f52878fa52afc1d98be751f021efa57b17c834f17caa312101fe838d0bf0a31659d01e31610c431890af0833890aafc18b0d283fc18ceb86a47517c7c471957c3c6533b70921e0cc1f22be550ccc40ff425d40c2f9982f473757cfb0a2f9f4545ea4e3419b98bc9d110975832d)
(br 133
(br 64
(k 7 11 0x1f4cc026742b06031102aa5e1548878d0554a1e855fc36dc8d2740f1521848febd03c54360c054c424870543c340c46dea4400e26f435342cc5314099da95b91a0a848e6150d83031530a8481567c8681804c389912b7008698aef4ea2403b7314d6938404e2d481b6e096347589848fe150d83024b70d0303fdef4e87f11b74dd3)
(k 7 9 0x881f11d31340f9d93624068260c45a4a90631a17a9436dc09848e6150d8300d69734d0b1545e20c2c1144b4c6821b560c44e141859a633e54ad2061a0be220697ef42c00fbdec161883c5598af88e980606858e66aa0556622289694d77))
(k 8 12 0x3b8a8ee76034ca4d2d2953a0d328f69aee620779dcb310a8aa762e4ef5e1ee954c7b34ce89da905afe9db7091950596d28a8223487faf11773bd38d004cb0d12a1e2689b726a018660d26db96a38b70d5c8331db36019fec36dcb554835b84fb75509a5e620bd3c864eb2892310d254629aee00f33bfb2936dc269ed24b767aac1dcaf86aced48659db72bc656acec195e213b0357a9a15a7401b12cb3b6e709d8472fca80292550840bed0d830c41a9b72276a49d2f625345f0683c7693e7c182fed2741f691b72d8d85)))
(br 76
(br 166
(k 7 10 0x4d31135542bcd2424d3119417dbfa8cb3a02a6c2af86204d52a515d3025072f05a4a5f8960c651a5225b6f3a4d858d0c431bd13b0aaa7a97e659d056957f5c01af8bc128a9252d9d0969634553e97c69314d75)
(k 8 10 0x95034c461014e431f5adc4d05035510c690d0164265311a40183caaa803328a8132d390724239b298e9af832c34e4b4157313a392d0e40d2b071fc9a069cb9c28390a968760e0a8be0120c4c0fc869cb9e9c688dbd21472aa5282a32828197a39922b90795395fd70d312135122d6945059106d21a725ac61364456134ac0f20e340fc93d9ce4342c17c7d3c5f4d01e670b324e62d690d0375))
(k 7 10 0x310ca4d312949a158dd332c5fbc93554005272c6304aac696e027760c21995cde424b1c16f64ab9a6afc28a50098809855512649909e842a5d34aafeb85779279062bd2c681115e96a434da8d2111f07c3de45b0b47fa1515c18482d6902d097bd34d75))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch969 : ClosedState 0 238 (0x10020008c000000020000000000000000000, 0x1fff10000000000000000000000000000) :=
(br 133
(br 95
(k 7 11 0x128790b8982e9e2585c042506c5e9c1c12a78bf53b782e7907132a4264f93fc1091ce421610b40e6c091b0141083364b9624ff4f00c2a17d83fe02808d8056f3689e278185a0a0e26a203b8c2a0ff59e0ff8184b5b1840aa2019f096b60aa88220b3292863410bf4044b12cdeb72d2081cd8cab14480fd0b0064a3442ff133442ffa965111b0d)
(br 92
(k 7 12 0x824b4f08eee0b0f03c9600cf5040407b08762e05d3c1e4a0bf7360bd0846760b9280e793e6703c946d3b0175b25b3b286101258ec4a079bd945b118fc0e6c34012c684170193b524a0ba5c2d86d4b285e1f3b1b09a055111811f6a27e239b0496962510f014120326a58232d8f8b6160a96cfc5c3f8496c1b53f65ad13d4113)
(k 7 12 0x940fd9dc8902527f84c07e18d83f413fd2f863e1646b626c36133d0ca7a5e26c260225234103f65b05e0703230510096b180f0d84c95940147002c5233b81b69d81a0838e022505a419b0d2e5de3d10441b774cd8acb626f61287602328ec4a20cd868ee1f8f4b43d41132f21)))
(br 163
(br 88
(k 8 11 0x7e904761d8184e85c5942764a17fc150b0153ba22203f5b2a1528b407e81bb3a201fb1223d0c0e9803f5344441b892043e6684f46842f277441284c1fbaa01fb863e16b66388207d118e9fb16c7608a0e8b684fb08e77a205e3ec811d104c764fb16f1c7c1f0e457d83e8872072ffd081a0700c2a1745c060e4a96276730fd19a27f9c9020f8e4a8ec3fe0fd093ea31968d3b733536bb126980e77422f901)
(k 7 10 0x45160deb6ee4ac58f604b5a09c81199085a641a505e827a0fd8227b2757216b62a1de2c771ddec0b5c8c722c4cca9aee22b637c0ff893dba26fb1c04f49d628d602124484477655b416d0259903bb8a5411fd5e07776d1a282d61de9441588496c5d015dc09b10fd978b10912f72775b113b))
(br 138
(k 8 13 0x23ec2fd4907b35499f2585d05f6cf254f0bf2e8b74edfb3509aee2fd04b7e4e9dd7f61571e7c47e39943fe8292de3d8893ddf8773e8219e9e4947c8cfd39f0948227f3f4e756a12ad918b8964100bad8f919368205c8c251da0bfffac26d05bc49ac45fa127dcbf27f8133e820a24c9fe13fe6d2c1359c5fa5ba6cb149b3a08ce20cda587fc4b0b89b5510c0493fd520a0fb3a4a0f5e385a1e5625a462c48d2c128ed62462e11894760f4b42dcbb3617d9ec482d3db11ec871d073c232583b23170ecb489238b4cf2488e039bc7129122d3b416d01)
(br 108
(k 8 11 0x1a46de51144c767808bf406b78a90100a22f2a25a2e94e5d6f0b63b1351350aa0681e391e26019280d2132a880a08d278e1ff24c93c7eb1e423fcbc0f3c16bc876528f25b3606da02820aed48e3786c6d06c3fe0a4fb173c34068d8940b01445453c53e980d1b0ae9d6caa254997092128986c035227ebc6aaa578361335124011b6df304c49ed238496d012b04c2ac4f68a72aa4a3e48e2a46c26551246727fe383b1b0f75226da03d6274941d8daa8ca2ffb7c6ab623e5ee2ecfe983e031ec25410447ea4635d01cf17)
(br 98
(k 8 12 0x1103f6012f2d1dc07ecd4bc952e0d50baee3aa83f616ae4ee3593070bb321280c33f585ada025e09402ba2e81839181216c465c2d8025e3e00da91958ba0708f91302d9b6d0b43fe1aa2278b607ec1d249f579b4070ff86cb85a41082fffeb12c2349a0e3809416d010501cba0820692611049634168884a5e7080cba0e178115d018396c8c5c248380fd83ae9aac24d08c22b72e0b4072317e8230d00c1d2c2e839c6031741c8c5c2e8380723034101cf)
(k 7 10 0xb78a2dbc8c74126c340c890396e5c936996c3f616d4ab107ecb53d9260e062fd2c52c6d128078e820216b2e221765e2c970232eb60058f362509c9b68032745d6c09fea7175b7b02225975d34c6d01b5232b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch978 : ClosedState 0 238 (0x10020008c002000000000000000000000000, 0x1fff10000000020000000000000000000) :=
(br 89
(k 8 11 0x3f61607ed255c10ab9a80fdbb96a560fe58e07ed5c971125c1fb2d40e4cb1d352ddcde2407ee248977099df89118501416ec889322d5849a037f06e0fd26ad62424aa90244e3c983f60eee760a477b2350a4aa0fd8396b4a1680d559725c9d25f9497075d0fdc48a839ef0a8b501e0613de4e8ac089211990c9d9508580fd49570145d069b8c300c9f29d5d01fa1a2a06c06d62456868abcf27d81241fa1b5a125740bf6dd4907e86d5e382fd9685fb890ba17ec3c3fb43020920fda100fd0f8105fb37ad00f0d15f6920fdc70b0723)
(br 95
(k 7 11 0x89142f2a52843f60e0a4600650828c7a1cf07233b01c6f1ec0ebeee11dbcc75f31c0504ef4c8931211dbc50e78b81a31e873d7ccf01072339047af408498163d083840e1b1c40aed091c4841cf016839049ff8e027a5780249c703fe1a162a1e8afd0126c023d904ba4dcfc71ac344d26f1cc70d0b37)
(br 71
(k 8 12 0x6791c0ba032307cf5f00cdc1b8bec9f1466f1c9fcf01001032317f4f176e390200c8c2f9c409e94e012040c8f3c3c03f9c2fb17f3e0411f381ff43fb42fb370b07f62fe97f9e1b8bec046c471749a73d7b1cff63520416768071c3fe25c8f90bec2cdc007e91f385b1fb42fea38edc7010f00e7a7b01e5dc715e1743fa5fb078123cf490df3628cf99c26974df3dbe67c089b05e7f3d1c1748c1511f48b45fa748b7c4b54b2146ecf170155)
(k 7 12 0x1c3fb0246008479e7a0073bd94091812d240601c4c0918650744b5885051c8ce9f4d9b8461e178e1a61894763d8bfc3d3d892112391d584fa6f3c11f1371ac34813588527f86f367a025bbb4020d49c755046f60dd0a5fb9b2250a390a27a2a05a048f0c8505dcf3d156502a7a7b0029203230f4030bedee2449214046e29a943c2f1c18e0f02466b3bcd))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch982 : ClosedState 0 238 (0x10020008c000020000000000000000000000, 0x1fff10002000020000000000000000000) :=
(br 92
(k 8 13 0x2a8aee46395bb87a0903f82a74a4f4121e135dc4e8014de977571fca4adb4172a4133a0b024aa3d29151be012b00362170931c170d3c41acfdf05fa172b5bf86a16380aa9d8992b0520eb90906de205c1d6a0baee780402cfa6c25e277c6c35561400f2d61d53d5922bb205ff01d9990ba5ff06b1e243a4bbba06037dd5d85374545cc70583402f2004bfe0173c050127d8aa01c73b0723)
(br 87
(k 6 9 0x57284a5620b157df373518edf772b84d77296d01eefd884d4b0380dde2e242f09651b1573b1631201fbe6ab92f0f4ca1b8a27b620f9ec5137a681bb825d541fbdf890785)
(br 72
(br 137
(k 7 10 0x1a1fd9331ca42124c0fdab9180babe3b7e24dc493c46ade148b840c995c8c04e4ad408d51757224426a2845a7a522a1345ff4b004b40fd9a97e2e109265cec319b86fe20978937dfcf26c361a0185a2fd00c5a96170185)
(k 7 12 0x3f62bb68ee293924c544b0499e059b89e2fb0fdc284bbbc9824cf0087ecec079c83f617fdca6e87ecec2f8d81e1b8101fd810ba765ff15c2fdc0f580d081d97ff3c055380a481a16ab6040c6ec9a1417da5d5c2c8c1243f67207ec5426c04f41202d9e9e1fb858f02c0fd95db41b2966c9601e0a161fb850020d9307ecec25c2e4c0142cdc021fb1551))
(k 7 12 0x997717c285e25a4d5cec29150bc463142e5d57cf2245f0a3c71c2ec4ef8343b118bb12026e096ee23013903f697288a8449bf689f3706e15970ff868362271cdc0ff9366e1be24d876230a87fc135dcec4615eb0ee762bc48545d233708c8926bbc280d6aa80107ece429150e407ecbe1403f61e522bca1de145115ad8f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch987 : ClosedState 0 238 (0x10020008c000000000000000000000000000, 0x1fff10002020020000000000000000000) :=
(br 85
(br 95
(br 133
(k 7 12 0x2a4ff0d8b62602fee260b808261bd98d8b32504c5e9c1c07006225a2d9a8362ef65382e025380beecc5fe6e31cb4066c0700a0e96170c707f726c5fe4d808fcb47ba9c1cd44c17d863549bd989d2d0b80e6a2636a212e9c289f896033e00fd29600c44b43f979b12e4b928392eb6111b0d)
(k 7 12 0x107ec1c8f118519b59b1c0df6823e201136d2b05c07ec1cf71e0b5bd2e15bac5c4429fac5d2eb61e3361b0bed3c6d05c5a9bc7010680ef11685c6e839a89a88a8496f11c1a2e3680b83df934ba0dc701391bc1fb4b92e9a15cd44d25c541b02ff57268becd41d4459929ee01c71182e0b85afea22a227489bed17f8044ba692e1a51ad2cc1a36b625e24462685157b3356b37))
(br 83
(k 7 11 0x14c5b1e5206e1fb4d09b75159fa881fb15c7ab816abcd8a22a28401c79b12828abf48995824239ba2a0e462235566af77057dba535bc7f017a5442e0382f3b2e2230dd32e09a0a0e1fb1446f2bec5cad5386e372f3a3f8e46a8787ec6f01456a231dfd86d54b4d77571dd3a0ff55ec40ea902af9d3555f863e11f4457d51d3ce0d8107235b)
(br 131
(k 6 8 0x3715cb6720057403f6858e1e1107c177b31c1ba10f5b230a1235b02eb6222ccdc027a9bc0e260bfc1103d98ee07c70f6b85)
(k 8 12 0x925a6ca203c8c0391c2b5830ea854173740c1c8c442305cdc723a52c2e9775224026b0f5b0d74a090de51e90b82a75975b16c3596cd4dc1e63d5c3d1f889d2355b7507ea22b8a63c17111441fb29c362eb62a0880e116b8513b315d1e11b580a839188846b601fd602022dfd1ac975bed37b30dfd0f13e0fed3723c22ebce3a897bf16d44dc5f6362d80087c795c45f48247a1685cfc45d40b544fc07c79496c2905afe9d510ac5c445401e520ed613add29071107c0fd87ad91801118513a1))))
(br 81
(br 157
(br 83
(k 7 10 0x825b046b629a1eb053421063c93072d63027fe3e681705a5fb4ff3cf0a482208b73c0f169071e6c171685aad4113030a4235b1beb66fb1dad0524274a6842685f3c9405fbb7630b48200d8c3e1faafd07edf2fde785a4100c61b70fc79b01eee230fef64d03e74a407abf58e5a411311)
(k 8 13 0x19e37232c614095379e3723ab0826e149c8522a4dc280893fc7cf64dae8b611b51ad048f1d5416c8cc363c2818c723491acab6391c49861311cd05ff853d9ac2d58888c77511e0f0a01fb070503e3c54a4c330e140e4060a520e18e0e52d60c3325218666c4dd4e8a8889d31c9fe3e276fdec0bb0da99e130f5b23a103581f1d04e4045443707f49b17fcbf1693ff1c1ca46383ab504540b445ec2d5118f12448389bc711417593))
(br 133
(k 7 9 0x599fab41e08ab4dd9e00cdc0882337ee9f260a4444f88d08a29f9300e2ffc9fb81488d082911047ddb6b44d8891e51a12d5b4fc4c2913a3e289f888074123ca4655b1958600ddcad2913116d0055104e3ca49d2d4fc4c82a3c9a522342104441fe84a4ff2851211bf071420e1151931b)
(k 8 13 0xbfeb66b4910a36be0794436044d61f9a0445b35a0b6a4835f98a3366eabda1acdc3642936ab375505b35b68d95604ad3586f2612a3ca2288bec8f2d847dc3707a15ac4c150a4d70a1ad04a14d948ee29113755c7f124c2f83c7846b6110264906d0f29c38f0bfeb6638bfe23ee1489201af8da9325070caa127db7d6c236f888d89e047357c6d133f142be36a48dbbe4f9e226047c53c209aa499a490f0079a3b8a5257f1dac3c574c317f313e4f9a82fe38e26135865b08f893e4dbdc419f3516c520b88f8e38d611df3755cf)))
(br 69
(br 87
(k 7 12 0x10a3b076852f3b90a822305f0a3b1ff8181e095051672851d81fd1751d62462b96247c6458ba4607aa0027282105b50a390d19be2105b40420b68687848761b4761fd4921485f501eda1daa87f51c3b65126124ba1fd3b0a4d13b0f23a107)
(k 8 13 0x1782fb2d918760ed54bfa00734231624676ab8e2ad9807f94e8d9d918381b298f2a81b2498e8501678021e46b7423e02d073b2bc54510681dd4bc9b638940ac4ad82e150b542ea0ef663ab40bff9e7617dd098605ffa1af1a83aa91c9857d559882006842fed6919d8c6104fc3b0703127e21f86b2a885a5717cb33d934b4a475125368e6792457eb3ca900f54a38f3602831e1051c06925045fe27924230dad136cf4f26c34fc4f2cd7c492147e4e8fcbf6bf9e10595d44932868d9725097c4701f49188e8941015b6d))
(br 73
(k 8 11 0x142b6850133fa116c8eaa42142b70af62a91823aa838af449f942b631cea5a0ef72609b3c5701995d49b473c45775510ea07ed1d5e3c31cff3c095dd95d44d9f826cff71269d1d6db400c3c6f9a46a7d36aa6aa25623681c0c4c4958b8dda44ac4dc8907192ee11fe85d54103cf18f9a1433e6eaa248c7509baaf68565b1426eab9fbe2095fe15b8c5f4b8722b6f1fe8235d1bd040c5b0187ea81e1236a4c495507476b)
(br 87
(k 7 11 0xcd5f104133f2846d112911226cd1ff119a4da7d54dc0f1b03cf308313363b0291b3ba137ed17c6e2347fb4f9baae7ef99e3900e0a0df2f11b4dabf6141b0a3e33658cf9b8521e1a33c1e7614904290f6d47)
(br 83
(k 7 9 0x1871e1691c1cb6679d48e2215a4c475ba70f15bdf0441132ad86893071956cd13bf4af91dc52aff11751b0a2f713044775b0d238b6428a426adbb88bad6809e3f88f14f0984abf9e0d1ee9e9b4715cb604d9c0b89a78ca4e928d8f125f48b479979b11753f)
(k 8 13 0x1bf12d911044550bff9e75a17b0b93bc48888e0d7b11c1a5e4205fefe1724202fd252b91102ff8394d08a82d070c7291683a8445d5ec0d1551c23839d85a32a8a3cb605ca445d4bc20ad817b91d5dc46264c3f0539a3a89c790a3b5515c3b3a97ad95a3f1126eaa0dd577c09958de975b1bf0a3b55cf132898502e975b1512eb60daa9d868128ed6c340becac1b0913a2e415b1375111f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1002 : ClosedState 0 238 (0x120008c000000000000000000000000000, 0x1001fff10000000000000000000000000000) :=
(br 133
(br 152
(k 7 11 0x5714856223e078581e4b816ae012163d9d42948dd08220783a264217845049c470980611098792e5714847e97b16e5a138888a015ba382601ad419b12e220243f6ae3d8121e5204914220481a08db68362786cbf4e169dc3a0742c6b4e169dc537e0e0021fb6288da76fe92f86a36f609804395ba7a34351b4193)
(k 8 11 0xe93cd80f97610291b0f0915c220882f11a11b13c475d8066c031b93016520742c8e039309d350b5700929458e8894213e128b1d272113510848200888025d8292d0e87a2741019b6d18e27678083d1049c066e4c20a4c0c3d33c2fb6d4981d11498bf8339a093808d811149e801670a46c2c15c5216ce058db681b3d05c997e9b1f80fddb92c209ecf8bec29022ceda0e92c2d27ee24cd493148e92c1edfa08dd981d21498bf5114474440259c04079f41271379))
(br 138
(k 8 11 0x104f406d6950d64c2cc9b3414acaa8932d8581605f6de0fdbde9a488e23e68b2aa498417bd312f2616933f5e2f8567891d556446a081e1fb1740b4341cba482895802f3262e9e47901cd0f2021ec82062b595503f639a08169397499f08455010ee56a25f0e6955559036be59792c41fb34d272e419cd052416e41dc5af6b61072e07ec3d2407ceca858a487bd9092a4eb99ef4c16c48892d588396607779333caf490b22480e3abe4c16c18aa5f9bd271ce6257b0d1893d6b17e92651282505016d4127)
(br 108
(br 77
(k 7 11 0x17e7b20aaac822b324c1c110f3d8922532a0a382637ce8223e698443c93410901d830fd9072e0845ab201417916e035927c0b5b4651687fd3cb20af20446d26952b24c0f11cd03a42410f25a1d111351)
(k 8 11 0x1e455591a7024734d2616922c820c2e4d44ac8d02c2483474909b512b155646281a0c1fb4907ddc8794113a922b3ccb892790fd92acd510b3262fe684a5955205a634e847b930b49af0a255012c81266a85069b512b082123292f06be31c2d1d26e4145167807e8b6a386d57108f7266a14414d0a4cbff762ab3c0928f8e3892cf07882da027a28ca85607a3856832cc021b0f093c8b20e80a96f22583caf1d2b510b13))
(br 103
(k 7 11 0xc2595505101cd0040315acaa8b2cd2a91607edccac1f7720ac4a2cbcca88e69902c76b5fcd0952e6f07482020086a8eb2aa144ca17c6de5b42cbcca851010057f346fb1d6556e4112ec475955af05047cf194f426948cf6541816d03f604965945d83602a2572a23a04090b002be7b9a5d964a1011437605feb28e6a236ecb20195552f)
(k 8 10 0x45b2924238821292248174f5e0a093dbbe669259f0224808291aa4b351cbc025244a655b20c4184a48947703ec09ed65412702ca205804241049c251c4c792348eee09b92de3c91a794b0424eafc58b1d1ccef64c98472f1e48ee642098bd5c3f624ebc2eac9e6e42159841974862e749e5c4ba49640924e5c4b4b916a20b720752e224e2394247512f0a26a052175e271d1da1605848ae29470f136d2b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1009 : ClosedState 0 238 (0x3020008c000000000000000000000000000, 0x1011fff10000000000000000000000000000) :=
(br 98
(br 77
(k 7 13 0xb974492e883493380d9b05cc25d3fddde38ee3097446bc152e9adb89f0d19c6fedde38421faf1a9588e108689f0d5d892dfd0619b4f8687ff1c2300e3e235e299a828b202a482e5900fb054947c8834922a3867f8f95e07ee995e07e9a9ea07d81f441f35efddf58c5158686567250442a2e71b058426b566cce1b5dcf)
(k 8 12 0x37c15cf86c34447d263b59fbe4706ccf1bcf86b586b371ac6beddf1ad279e31c7c10734a78ed693bb0ba495315a4d1cd4239a822470bff64c71a283bed626d0e999e0ba0e15350d59e4fb0dcf3be36931dc2a63b7c44ac13e52cba150ca63c48c7ad054b7712c1bcf184bb6e4f924ac4fe3828886ca86b69dd9275e05c475d05f6920a0499c2a566a035749324d1c498286a48ba0d2b0ff8bb1f35a4fac71b082a07c9288eba1741dc61517cf81))
(br 168
(k 7 11 0x8d78f44e889dc844ab1c84951a6ba41c734c2241df26da612ee6543624dc3b8456c959305c3f3b868a153285dd374cc705dcd048c2747e4e220fc9c461dd305a4e239300e63a09474c279303b7e227a0898ecf1a93ca8a82239847745988d7863372c8c759f10226f9e69a56ec8e6991211950dc985)
(k 7 11 0x895d12c62a4ae9b80fd9e8a84aef889950d371430a269e88c220ac9d7cf8e14f8889d459cfb57476a7c34953981f6ba464a81fb231240d147cd9ede4499e8eba41a54afb44903447f367b781a573e2a4e083e18911174822e8348c4d08904bb6782fd1b5d89370bb07f322446735d208f167836cd2a230a0474d2603f7a675b3e4c9c991762493813d06d7627951517)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1013 : ClosedState 0 238 (0x1020008c000000000000000000000000000, 0x1211fff10000000000000000000000000000) :=
(br 152
(br 133
(k 8 11 0x6082a6111011270f0fc412d93a78abe716d8c3088958b6118b0ec115b2093cdb688a373dc7e3042aa2410393dd85fdd9384e4ff6787e41bbafc162fb4f9305622210c22209617c22dc4585bc611852c2b8b3613878ca0a82a4e2213fc47c86e156fd8de4b17dcd8b62b5bd385a786808d98f82c116095e843282c22b612c2c22aeda1d9178208c7e222a32952220a85ad939426085594222b85481070b931b)
(br 98
(k 8 12 0x81081d3ab491764724b3c366a2b79c56208546e05b431903ce1bf100fb1fecdce70f15dd803f60e7fb49328473e5463e789d3b9add9a68e072466d07819311cca368740fad889aecc650aeee232a328474c340f16c1fb4916e3907a4a28496d127ac490fe713c451a8d8a7b71ca48bec4f758ac315e647ffb9a2da921f7608adb365bb15251c9b1fec1fed9d375e68b68ca1e1a5f8c2477707ec438d09a398d07ec1f21742b8a0fd8231a0fb0e5c61517cf27)
(k 7 12 0x8958ba2681fb5b0f2309282034928602e2d74824672088834a6aa948ca5458e8a8275b1580fd8b6161e4608e9b9e0456c3614732b8e6116648f8c57398924723431248e82720360d6783827a723a7e56c1b07f61ab211a943a563adc201f66ff37ea3eceb51bb0fd3a09e77049d2313a4127a52bceb271da91517)))
(br 142
(br 149
(k 8 11 0xac2b1715c825789c44146d4a8af43298af9f02bb859c808e4828222f0a24c149509c6393828bec4431c2ee495639390863a4e0c2c4fe393a3803eeec9c2e16c9c3c3fa74441594540aeda16d942fb1f11b30cb82048ce4fc713c5b056511271260ad9c9f4fc717d8421149c180a670d83c5b4f650aea631d6d26ee1502a9e053088cd85ba813e52cb143071ad4c20425ad042a1091c2d9352c5b05657707f590527413bf8284877275b113b)
(k 8 12 0x3b0a875e79300a9e24c14de6c758a82e5d9d9b9da17d8171516ceeec1420eec5c9337751b0ec278a9d64c4f1d9d44f2cb6cd8b90b94e4f271513cb2760280a120a8b815934f751b650ec152700b154f0570b23ac82a3b4fe7931e29e375d8768e27ba8570b15c768e1d8125775116d022760a93cacd84e1390ac4571d5dc50dc89c542cb903cda4e13e542ea16c9cec446cac270aeec159daf80b390a80887fc9ced3c110ad02c7f10f43b6bbb076cab10ec449c5709db417850b0fcd))
(br 167
(br 92
(k 7 11 0x230a8ca7925436144a8692a4a9b854dbbe1641a2a1772256ec370a8bbbf6d166177c42856cd2a1a038b6576d01a0f0a59a541a2a162e13ec950f113ec7d6ecc344aac9760d090356f7cec01fa2a1a024ec2bd65a9843b0dcf023ed09308ca3b1186878832fd994d13b6d27093092b2fd060fdb47a27b579012da1956c123e9316c12b3498595209012156505270d75)
(br 102
(k 7 11 0x204160d0dbbe24c0892790b2cd266d619cc36e4412d42b420ab29a3e62e5989f6078377c0d258790683f29dc07edb45604ec05bc82eca9319449f1817db6a58542c35d403f48c5091cc83b610ecea1aee3999504592d5e40b618ec0b650d1527)
(k 8 12 0xfcd4ac280d230e4a123570db020d41b9095070cabae70a21ab9020d41170092b01a0fb398b0e5049c95068120fdef9aa3c8341c490684c08c12c7548c822c9bed14903c341c9cec89016920d230dc1a2a1cf35260dc2e852a498680739c280e77891348c0b2240f2a2b920a174831239c28f3c33981742952306f429515170e406e783c8c5a84964f201fa1e1a2a4e10a0f2aa10932a4fb2577ccd08e852624cac09126500fd07492709c37930d3bd3)))
(br 102
(br 182
(k 8 11 0x4eb336da2cc98b54db6a4cac5f0ca1ec2078b82ffddb1c11df0869a0f0b37cd00b05c9205a61345f6175e4e83f68d0434d17d83e4d07e385dc9a601f942b02760e41c079348e6407ce88847070f8a8720a8e6751a824e920764c2b4ec447c05c44fdb44dc48edac1fb69ae05a61d8e3239922446821526ce64eb293a76224e1c8720741417d9c93e52c27f1c5f61597272e6865b85c449f0399325e3cd80f1765150b0d)
(br 177
(k 7 10 0x308c161cf05f239da6db4ac13b0e683bdf077a66b275b604153685817028ac8c99015dc82720285c54113b9d93a482baf0575e859f0acca2e17ec05d7b982aca0a06f65112704f3e4f314df3616ea408218ac447cd66db31a207ebb8c22b11273b0d)
(k 7 11 0x563a89f3c4d9301e0a2683cef34cf138271f26828072687e04228f9349ced246783e2463c4817d85d787215279f1124f90880b4493e423360584211b30b927cbcc4b982aca0a0bf45f90b3ad2ccfc2cb3279b03c3f13a7b289f279393e378ae6c390bfd3c2c5f6ea0ef675a6b6982289273b0d)))
(br 97
(k 8 11 0xb52b9504702468460a171dd080ab91dca82a3b1aaba412bd340290ce42e0e464e920ee0411b093e682a051d876118fc9f3c118ec9ebc4a9dc286837cd135243f05472161a1c81a2a2c807e8a872cf07c486f6938560382fbb5cd0f20fd8380b1391a6a4822650ca3aba0aa14112307d82263cd84ee609f3723ce4ca996243414329257409d248d34593c86f9a09c5f6206ac03f7dc9d27762e8173d241c498ee2fd8900b8a57bba48c5073980aeeca110d3b4b)
(k 7 10 0xb068150b08c2b3f7217d94058eac4ac9505594345dda92a0beecc35e414539ac344933cac9f42805ad770d953b1e5265389e2fb03c0bfcffb364f0b0d751641db0e689e45e7964ac15038123e92418576af21180a32b0ba92a63c1816ca2a344ef8e233b0d27))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1026 : ClosedState 0 238 (0x100020008c000000000000000000000000000, 0x1111fff10000000000000000000000000000) :=
(br 142
(br 108
(br 141
(k 5 7 0x819319ba63a4d926260d0b03c139b6d01f0606cf81e2eacd3a3a419b27)
(br 96
(k 4 5 0x2752a3e2212772560d0b)
(k 8 12 0x1d04e425e138881a148444c2c09c7484ca12dfc442581f3d2c901a250dc4d2c56fe07484cb8a6fd990560d0b2e43a7f0303596040b401c33d2902c423a0182c7565c100c16651fdd2425e07484c5650ac1b1704d2c46640364e423a0bfc025e4184e360342c9d0e93cf8883f449979040303594a606a42f088761d80f24bf20ac16069080c74031d8a121018e8ffc031de483e40301a1621018ee28d3293744e5e266744425257a41167e8ed4856250ac1a16074ac275506908560d0303594c920c5f92740fda92d117f05)))
(br 84
(br 98
(k 7 10 0x3c48e751ac36ccdf1551c0e2aad8b132ef8aacd476b3505b8616ac41c58ca8e8bb00962470d0515836cd11d621a1ed7020e8131fd9848eea1acc2470347f78a068083f61e3183b8a7f0ca3fb03ec1fbe92cc13068fec1fbb10527)
(k 7 11 0xb132c576aa068b6573140282290f2848e112b6d194659300b4158db49402b69bd946c369e8d45315c0a3766015940291fcc2107c9593898652704405656d02cc6212a40acaa61aea08e6aaa4080f17f85e686a0359605b437e45fd0d4168117d8d802350042c4cab4206fac0d0f1023aef1fe903e6102023a58b5958e90719316649fc6c810d1d059585))
(br 92
(k 7 12 0x2e15c2c4c3c1715c4cac635495c277f0504e839fca61626098b1073f87417240baf14c563f82dcc29e2471ac35a612c5b76158081e168286ca8411fcb4149d1767c021e4e761582515cdc98b313cc95c6c499b6645722e85261619d3e2fb7b8ae37660059f661083368e31ac43f00a76a6649c4c1f15c2c7f0142589896a6640f61270d75)
(k 7 11 0x2a8162604cac99056d2e42983a64149501e02a5838742c4e14273903b2629a6705d40bb2b72aa1312c2e05dc9c82b176d0a6160378c56daea4a962d676ae239946d371acdb0a498cadaea4da0c4a722c47432cc865812383b6817c1cfe0a8e18a0e1ecab16b3b41))))
(br 138
(br 100
(k 7 10 0x9303402756d01b73175508caeb61d956933d2e476e7a60041b7203c3458c0809db589221328032600b68f2553a405ad250f20a061e4140112d4a4ac48c490de8d3ac05243680a2d693eca3f801c707b16b27)
(k 8 13 0x16229017b52c6fe646f094aa2fc607ed0cb107ecde10a36aa2eba0046f650761fb14928d817d3cd0362e0155077621a96e6124aa2e0fd83bd3291512c76752c41fb034aa97725a84a96152e8bab8923cf184a2c9361b01794b04e3600a484b01551540b93a48aa952c49c049fe3e0d9020b13e685893aa405240b9d46c1b738049c943c4a89617271b6682b0155b50ab0235858aa0203d1f20d924abda2a8093ae807a480c0f0bbf156c40f0140d6203d362fd2e67c05e30b4b0d23))
(br 130
(k 7 11 0x1d42a060b6da3b0f0a9d46c0116a0a0560c455d370aeb6ea36f20385b1f230b63e2a17416966e01863275b1b4319d938087a4826174ec0b133706c1b0bc9cec08cae368b0b0ec9c4c3c2b88c9f25a80e62aa5ac4e1f32418951d13da836270f2f052d41e9322d26271308c0554978e307571b7525)
(k 8 11 0x34812381a05f36178d86b782c2882c51507405fb876d61d938880d3bd33341a02b69a62715022521ac3504ec0c1301a520698a4e82764a09827e26ff686b08d9868411497835f6a093b68522a24962c5277892ab3105620fef149c34ec6c3c078682609a08068e9052dbd6c208986f259066c73938786818c50d2ec26821049c3c941db14524125034de415b12c4b9912c796f05111b75))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1037 : ClosedState 0 238 (0x40020008c000000000000000000000000000, 0x11111fff10000000000000000000000000000) :=
(br 108
(br 168
(br 134
(k 7 10 0x7485c9a540b5e42d6c0b41e545c83b69d8161ec984f2aee1eaef26499387f933f2d9783dd3154da05c99f80d0b64c2d2a0d8eb267a0e523f8ff72428fe7e3f85f4a740bf481afe1fc2c7f29792d11)
(br 162
(k 7 12 0x2f7f3b9660563a86f57705e22629ec9f23d9dd0ee427c8a4272f7f1fc827cdcc580b0a4f6e429770527e5b08bd81a07ecacbf242c8042eaa154b245a597e4552cc18528b27e8684143458a5e41c0f3ed27591b8055427e8b20f9548ee49858a4bf21a0767c1d08858753d29792d)
(br 141
(k 6 8 0x698579f8aa6e9fd997c98f6099782d1dd34993936078998e930d0b04ff4f0981e1a1596d279a16bc41e419b6d)
(br 99
(k 7 9 0x1386f2736006852a12938d98e013a926160e9e4564e260351b2ffb1eec17ca98e63f59e808c71aac8268f906bee5fddd9d6024eaa09ced2a0b49e6c13ee8163b93ad85e4a96bf9bf40b71c2c1f05d9a5407666bd8e4e2fb0d)
(k 7 12 0x789d42b06c96ec1e789d44c1305d540415cd83f253c40256360a4744c257246c4a074ac4c5fa1b8fe96458bc2fd25f48266a2a507265b0a4aef25a14a54745f6163f87613b94e8745a0ece91d13a5a138e85296f2bf91e56c2f1481a0fede4b5fcdfa3c83a790742e796ffa7fc795b2b55e07e93a1d99a90f25affd62e53a4b2ff97c8b17f480d7f0ea7a2705bc968cfb03f5323a2fb11)))))
(br 152
(k 8 11 0x3fb04551d274822659f68b1d270ca1a9304777430448e5e3ac1eeeca9ff2ec222106c1ebb65239fecec4f00aecbb2ec8f27ce5daa8656707869d63afc45f85fbd7766fd366a46c5c110fc7b422d8680593fd3ce9209766b3632844163726ea7887aea011d52a4c9e83a4e221e8d400d48034e4e425d8340f2704e9eeaca01793071fab8b62d8ff056e12c565b37e8bd39e217258ee4b17ea79ca74979dc297f03c8b350bce8528b01fab32f1da90b2dc0e859de2b359b4713)
(br 160
(k 7 11 0x2a83407e91c2b04734475506cf85a0fb27284011baa834813169c08ca8226da1a920d1cacbc0daa8345c508d9261aea0338bec2995f58582bbb1b90eed481593908440bf46fd2b0ba70455c07d3816279f4713)
(br 164
(k 7 12 0x61a1db040de9035dc1d60bc87e4a72381a06dc89e7c0d751d85da72ddd69e05a38985dcd04f77032386df8ebdd019d6991960400f5ee8fec2eb2d385a3ab28b6930b4f03f636ad973268e1f90703406a4e7ee41d3c8349c3043b42952b06979d4790fed4e05a791c4e2c173a873723b57)
(k 8 12 0x1105d94652fc99a328d83427522a84c13790844f03328685f913c261b93cbf2fe2783426ee0983709837260ea6fcb432bbe44f7f3b8caf3c5154266486902f21f900da707e8f332810221a06b2a793f41c15d38ca9e29cac1132a78ff40fd9d210bb8eb04f26fd034f3520acf33e0ae9cc94f13038b017d8684c2c1f1e42c455c04cac2ba70304d1cca1540c4f07b299a552dc4d1c1c792542f13cd95806475532816650191c4e2c058bf41347575d)))))
(br 104
(br 133
(k 8 12 0x1b816112b3284f196ec7fab51b86b824a0071eb053c949fe3c86e430dc14acc70963fd4f03fde932b06ecb337259b93014b1088224302d0958deca368aec1a91c87a12db40b1aa764c1c14946c0ff5e41108e6fd5b2b934ac8608816ae13816116d5b2dd84940b044f403858f64c578220e16089eb680dab47e22da579360fd92c1c2c1b568fcf6cc135b44526178f20e424e0a26498251132b686102888b1c19329cc24f83c2f9b05212710c5a0456c3c25219260a3a158c2a6137a4931d054b0b0d)
(k 8 14 0x28585f2a256ec2f0b1b18fe258886ed5449a86ec02a59742c4c0695a1626076cdaeb28949c329aae4ee5e0091c5b0b044c10b27130f025c118e23da4e08978b64d134ae2f6f02d744cac044160f722f578224e02c940b08869b8114d2b96c5e560ada0350c351541b5e0a06cd41e2eaa882430d10477052527392e4c1308430a60e96169a2385616ba261ac233235a68e90b02ebc95b90d611cd069552b920e0a286eca10114376473540813a10b07faf3096dc408e958c91d05952f85))
(br 100
(k 7 11 0x1daa99437154e49fa04e144ca4c1ced8cae0ed54291305214ea3b0ec725a3281b0a06a4cec498181a9aea39070e55c03c290b9a368036d42c184c593b0d054318e0d370bc2604c1c11c9058506c93650ca4e262981435d472de1946e056d00d1317db88e0b0a16fcc573090ab76e1388eda008a64c15d4270151ce42f1dcba4d6501a93e3155260e8e113b25)
(k 8 11 0x319bc0a2a83c29924c9541cec0f158af17948280b130b8be147f12753822791dc60b676a56cb324c1c9d3b84e0b2d5b0504c1a02a764d85d40d9541b665d8365426f4a6416bbad939d928aa078112b1717b68e49b0116d9b2b02d0b9b0d0223e350ac2c4dd4058d8b1bb5502c4c23e682eaa720585c5eda0ef2a22b1239dae805898e4d40b0112bd1170acbdb4a10178e1a058d64c4da39ca770b2742d0b116d75044729091cd449d091c06ca9080d9511773b2557))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1050 : ClosedState 0 238 (0x20008c000000000000000000000000000, 0x15111fff10000000000000000000000000000) :=
(br 138
(br 108
(k 8 12 0x1042e0e6468217430f282de3c8421a960681a5d0352c2307ddc88211905741186a581e39a0893dade4e03f72a733b06d262b29c86922192c345f4c0049d041fb1ec125cc8ea42316b18b80b60968160e139b59a0d730340d17da6c8d2c11d3e798b93a4b7ad8020fd8070d5cc6c5c010ec411193ac82d03ca8ba572e58dcc5d2c4711c47ed271ed4e5d176f550161e084050436a08a4ec0d1dc0f2612c8c9341277516c0d59115542dbdd48ae2a49ded04a53db4c4b2a8394806b187f47bd51ecae866988e0b27a9231725)
(br 100
(br 152
(k 7 10 0x55e24c1da63f81dacec39d48d693c91b55c2d96884b7477b1701b32a5b6800c0b68f64c23995b526b6ea3783ca91708a055908ef62e7e017da2ac829d5dc265ec5c2349badf88a2be9c8a9213f42de908c7f3e34233689b6dad0dace11926da0e1525ada7a921d4936d07470a97b9d210127)
(k 8 12 0x24c34d655334210d05c0d0104e920b8681b5876653344ee7a601f7723b1380a6781ff67e39384e76020520e233b1ce96456786e35428db98baaae86d93124799b3980e76460345c2c41c9c04931d8024e258b81b581a0be68013d0ec8c9c0711c9e9824af829362bc18f24b73b90931a2a4349f7901270f6e665175b43127a6248064923aa8285b6508e490d99b9ee6aa2e750aa3a80bc8f22da48f24967ec180627e6c059a7980a2393513da02926793602ab8e0080236cd16d2423cf86bda1755733b4da1ec98079f6b65276f))
(br 104
(k 7 9 0xaa0380e036b01fb11bbad80fdadd78281fb1bd6dd437895dc3783f64a1ec8c050cb107ec53095dcbade1244aee8fb352644d01ab60a2740e1fb257700246ba2fd03406092eedeb62180805a19748c0577250f27)
(k 8 11 0x9625ae96c5d9302d9387db8ee5d0fd816960a068a42583c996dd46b549a7ca228b599634b1a65b4987fe0f909333524984727ee9932b6f6862e01fb0707c82e3589c7907e300e5a18c1e852f9417152631707ef8ca14b9901ddc4b0022fdbf1243f6ba7616c962e7502e9f902c026ec112b73a6148977207ecec45116d44b22ac8013733cd46c5d55740388c1fb3b049a2a583ba96a3958c5389fe0e8a214b16a672343172557))))
(br 134
(br 108
(k 8 11 0xf29600d1ba90501a1f92a4bb7e2e434152c5c5f2c8e62d24c1c5c0fd80dcf175d02ef25f03c2e1a960b84b17792f82e1a0ba61d4340ee4eb286823c87ec3c9680d5f81a1f92d4b1d60f679680d2d4b6314e8e790165a1a0a2eb6175e409d041a065d590f20e0d2e82d148d91c292167c34145d5469b9844e3c11ccc9c108d480682db8eb4ac1034ec0501dd715dc0f24dd46e80c1c5ca493148763b93b68da932d954c5272f4125)
(k 8 12 0x2aa145c14472c8781b2dc0a1b0a0e8a42e760d89d2625861779b5486ba928b65d044775b6f034610693929a603154590f5d059030717b3c698686199270f253b0442f5b03d74112a80d1709ad8bdbc3b1792c28184f44409b0836f24093e77270d5b6f04f32070764e5e1b6756c95d5041841a96221ddbd6c2f0349c940517cb20d0bc0dac591103a0fd979285d06b796556141e52dbc309e408935dc35bd6c0707904930d25758b))
(br 130
(br 152
(k 6 9 0x5e6d0aa5f0a17926b6ea179b416bca34aa7603baab84e02fc6ae5b00a8abaf22d87507178184e2f4d2ec6850ccf19dc26db87cbc42898ec49055d5523)
(k 8 12 0x790ac0bcd60cdd5400bc85649d306a56039d8961702e1f92596221073537555d0032b470dc472b37aa8755b798b1a610e9c3e5d498d34c13808deb61560a6f0704e6a035dd349470495d5ae9805170ec4eba13da82d835aad8d8073792e0c1d33c9d7405e4172d5e41b838ac4e8c60f06b5171641b1705c96108edabc8282e3705d674e2d87437b311c6e0f06de07627457900c0363f8804352759077120e9122fd24829b80d8ef9b3c0d9080cdc5c13ac84ed39b475d5515))
(k 7 10 0x12c2f9e76258285f0dc5c8c0162e0a4615627cf173b251112c37170ec9408bab7ab8756f174110510f145d08b784e5c828509e88baa591c58d6551ac5d24c8d27253bcf1122e0bae894dc5b088921d88a580d5f03129541408c9c131b46cf4446d5b7541))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1060 : ClosedState 0 238 (0x2040008c000000000000000000000000000, 0x3fff10000000000000000000000000000) :=
(br 104
(br 73
(k 8 12 0x16275371a4428e128628e4a9c96275239b88e570764c391bb589215188426e3995bf0709417df8c892725e932589795efcdc7c1681ac43226e4401ad8ca38250b8062d58cdc884a39ad8c9c89222928ac4b00dab363212862920980c57dea28c8ff449129d462129c8e51f0d89fafbd19bf8f7b064098956c2a0cab8071a378544b5712d22060c8848e0b366e1ec643ab78166ce544470571e91084156447170843dc28c40c453925056f60d9c91c770b405f57b03191e32247015224219374d)
(br 89
(k 6 8 0x1c691bc8a0517cbb8194d230e49a13c78df272f2742db71c8214b168283c28df5f83944109952c0e90994142719b515)
(k 8 14 0x32727d499a4393e908af8123d2669750ea8115428ea311b8e6fc1c34a988f2935c2872463e11b1dec151ca8831690654c4794c280a476a29a1425094b632469a7a0467b6a17a681dd9408858f1c9fbd8173915ef62f2b91e572d32857c7217523c1d7b851ea5796ad918fde8d2065348c2988f3c12bd8452523af1ac464db4e39c82617085f40e51019cf69b51505c4a0cc78f611494cb4e4d7d7507c16b988f731290bd87212865348c19479f472476b8527)))
(br 108
(br 134
(k 7 11 0x920a25c03b30141e0df40c8145ed434c48893b8a7258c2245296512de48284b2dbb8bb67b4a56265c2749c3fe67036bb67e996f7dcc638fed7eaf3c495bb3b6048fd6698523595cf075d)
(br 139
(k 5 7 0xde0337205674e37a88938124c43e210dd9020105eef4c076fa046348808c62bbb955d)
(br 154
(k 7 11 0x18dbc75b18d9d60331c84dc8e4089c379506c75373e91ece9c084141cad0d8c7db661e484326e478311413b980de9b9ab9098c951398c640390853a6272ec44bcaa4c7db2a0b6a1e8cf470c938a41d0f44e0e11cbfa4e8e4d307ab13b99081bbaf7496031be6bcb12119cc7431829be21019b863890746a439e18d237e73eb07955d)
(k 8 11 0x7d598fa0e0c862192bb500502356740e4eba15c372db35a817c9023b421560a813d0ed232a5a0e081a1d30b47d3cd09e87d27da06541d6a3aa048f668a52074d3a6348192ea3979a82fab319023600c8ca83a0e4a25d9d59b48ba5e4e378de2bb31e47d0311cfade0e12c0a576a149f4762709c35472f5d450936fed0de4f5a1c8d8067d1bd986e1bd381397efb55a138dc18380d89dcc64576a3e869c7cf0080a07ea249c3b95ce63291815de121))))
(br 132
(br 114
(k 7 10 0xd3179dc14e6324d4352f24da62953191f4931120fa6290524c35bd2f3105af6290565d6334c520aee008941c2114b99c819bd004841929751acf629164923d928384e6b1484f2ae6358f44e14de80607952f85)
(k 8 13 0x205f55c3d87f4637b1204c3d8c97ab9ab7a6a17af407278506275af03f7aa603c28753d5e85a988674c578fdea98eabd8545290d42d4bc480c4d4dfede2d2f1743eae0026f9d8309c7c2bb50650abae6124b2720098802ea0e1dc1417d589cd41ad586cf6624a89c693539059731793c287b01759b254f618d781918be85e0b1213847138c979a8549793c287d1f02ff811384b7af6ea8a421f60c7325c6aaeba29cbab2490adf6145ea544c5ebd979885384306defa0a47c037b25758d))
(br 136
(k 7 12 0xc83e428c41e9c57830851c25a441cbda73705c310cbe817bb05c4b7dc5084320a6e9a4689a1a5cc844d10842733955c0f2b126e3496c10c496dcc9557192546b4ab9c2821730e573214aab8426ac686ecf1732839d80cca8b856378d05c5b054d235d)
(br 140
(k 7 10 0xf9745d0be4962d071742d2f2b81c5d2546aae11cd4be6c840d4bc0325a9c2580cd5455cdc8519dda2bf8958f15e9a9baec68f6070955eabd39b80db18f836037b07c03a75739089371cab81b3911c079e019b91ae8b8b62106e6ba629224195e9a86e472e80c7b2e82c297895393a81b25564e42d81ded2a6b3735574d)
(br 96
(k 8 11 0x25a551470b952c517717908179a806966f1a0f827cd3a0d2c1f2f170e4230bcd53419d2ce5143a97a7535378d0eafa18da8e45c94709486a0fd68d3a642599da1b16ef5ec13fce4cd371f16c27ef401c48d46e574ed45c2d1a6a696118b8362b55a4cc912bd86e1353354d193c4894b3485c1da252c579c8dc5ef41737c1ba597fcd20c9ca073717890370717231dca8b9056e6766905fd3b2f210266f1a0ce32260c8841534679d9be1bf2b122107370439e2558de68a1b3926cdf1b1917355d)
(k 8 11 0x1c9740e8d576342f1738c03e72493c52f00327f10e8b66aba9a1485d891c85b0def4e47c5a974f672522e19f94065b1be42d9e89cb45c89c2717ee98f6275b3534c63129c87a522e9a0ba6a4e0b4e643c22d46f1aae9be4b5014e6ba968a5a82d9ab78dfb3492c157594232f4bd47d9685a9604af6b66a9a3a41f20296a065ea4c529b920978c0a1cc9fa25037b1920a5e8a48c57c837be29735d172f19)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1073 : ClosedState 0 238 (0x240008c000000000000000000000000000, 0x203fff10000000000000000000000000000) :=
(br 132
(br 161
(k 8 12 0xb0329e7a0249ab65989e4f16d22847c3381e2c228dab425b40b41e3e1259c684e83b682d071fd088ead53d9c585ab98e19fe0041f443e84ad6d0741e69b309f660ad095ada7a520120e7a4582745360241c1904d98690b1a806193d514f07fd538042e364c452782dd105a535ada13413367ba294f1a05f62ff14cfd5a9f6613c125f260f8bc9ccc114b43a521be4790c8f88e199b0cef68b16114c4329a259a26f94d8668a02d4c323e1211cac03258dbd)
(br 143
(br 81
(k 7 12 0x176a73c91629ed29c53def68191b066ec17e8083dbf3a234806520cb7e44d45d3d580619810d21ff5385e8b17d829348cac49fef14f04ff78a780201f1d26709276e7fd17d8789e7d10c0fe127808ff3cab2ac5f655e796e5fd5ed3908b33319f564233e84cfab1e5525fd0741e3789457e36652268cc3f7bbd45)
(k 8 11 0x5e821039799845e28784ff096a4b42c0b19af414b68857a085ec21070b03a86665fd450d20b024cc0473859566614886f69c6d5e82fe8385886668b5a1341236348ad27f85a780f0946f382b21948569a8d02d3e9c8501e521605de9d217c8a67b2d024e6148bc1c7b2d1d3345b3126213f5d82117d87810a69f87b6d006d23317fa4c5f69e15c66199fdd9da1e048df3845b6ab8037bbd2b48410c5fe9f905e2ff17d99a28108438a8a4a22c438a5624c1c42f14fa735))
(k 7 11 0x1b27866a706c127a024d846d9c98ade70e60ff70d3debe88dbd09e2fb018d847e711cc74f36a20734fb30ff89b6722c9fe63a717a6a3199d2d1464ac1cca4731166e2cac450f0cc6783c3686093d09fe8345017904f9e5e8934fcf0124f1b6fc9e8091b1f51b660dd6f38469ac98877b4e06c790f6d05fa17be8f6338dbd4525)))
(br 102
(br 140
(k 8 11 0x36ab82e29c5c04e4098f934350847fd3d0ae16261e120194e1e53808019b134705f2690bcda930fc2fb313504b9e32e68ca360bd44694d3d989e8322505c6c0b9366821352cc2c25459e98d392656b69161f11cbc9c11faa255a7a09a5117e9a85e4d6922cae02fde9054483a597e4d2ce9c5c2c4d3c0db6a4c2b53c3e267a0f8134d6d11637261343e1f9a16234bd162102e360bd38f9e6134dbd37)
(br 152
(k 6 9 0x58b05a16ae08e2e642308c4f1c815ee2c640586f36650931febe8e514cf0dc076af18f42d3e2ddc0b02d5c0b2301f2c52b8489e13192f)
(k 8 11 0x2f26988a26505cc44b7908e7d316f8b1f45a938238583c9bcb344585828a79e926b30b050f566de622a01b05378b13c42118daae9a13cf427166214e5a0f4b45fa4b1f0dcae2f1707b3d4f07cde2f341dcbc34bbc5a7b28c81e4d86dbc1b4f05407c978981db995d2c6523a981327498abc81b455e80c918bd1400c7c8c4c9c0c919e8732ba58ae3215ebc465e179a0385f6606cd47a17d9878af6a4d3109)))
(br 142
(br 96
(k 6 9 0x24534d5b4131341217e8622509a5f48129fe52c2a04d3e44b426898c4e325350b09f9a311b47d0dd98562535e70ad9a2512cc69c0645fa368cc16969e09133f)
(k 8 14 0x158ec0becf5663f1383307138982a784a0144c1cdc66d384c25c3027fe8d38f46a0189938c83d1b2f4371b2513f34238654c36589295224cfc9327050679a9324c764e9eca26125e3a49c2785884ca3a1086e5986e6a1d21665c73d4f930713c0c814bc4c2f250a73424432f4364acd3908427694d8b07a52270663c94d98764e262cc8b3d4f3101d3d2903a274f07424cf340485a9e7a04cbcfc598d42c32a79e838652f279315))
(br 147
(k 7 11 0x150c85e4a2ba14570b1e84a8b1663d8b6905412764e3600e2af203e2c1e87a0a0e2aca1195c332f2593046570922c325645b28990908a4e5e5725bd0198849fe3225a702c2f33450bd1615049e8451e85f66121e85209b3151d057a10b02c67a202a09e76385d6893198a826cc8b1260a2a093d0731)
(br 152
(k 8 12 0x18cce64434c91a2c7f1266601da83e405c507ea4bc2404e440cc0c4c656a5e07c458d23015524f1ec3d23a78b3903399733548691116648c130db7c6558b6978493811c8a788d370db222298a7ab9222283d3fe8dc27229e21da82809c6918ef0281f2d5691a7c88199e2b922528b1b1dc1727c8c99c876571964c49916df93d739d2ad4531057499af3952eb2a6c4dc4f2ba28d84e59948ec0527c98cc16b687c6d4999896910b57130907)
(k 6 10 0x1b278679a599884cbc330cf3454240f4c53419e68663d311502619d68f4c424473c85403269e59a131903c2466a6d5b4e279e826cda389a1f0913912701))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1085 : ClosedState 0 238 (0x20040008c000000000000000000000000000, 0x223fff10000000000000000000000000000) :=
(br 97
(br 108
(k 7 10 0x6f491899a02e92e60b8ed9a3b571a668cd33090626618806275a24f68bd28977744827810066756e6ca17ecba2eb283499b983eae8ed0833b70cd94730eae93a483f961956059a6cc1fe624202e0f42013070fe8de4d9ad605e8403f4864d3afcba0e2f261650956922bd4cc46fcd1d29)
(k 8 13 0x188ea683a5224c4e9214c74c4286147292131263ea98e857b44149aa6f6631e0e0d312352b0694d6f029887669134d644650c5365ddc248c69cfa0cc041903090352b215e84c5589e14690849ccd242cdf4d242631ee6488931a02e0f221420e2f92459a2eba52508c41300cc465344d12462021881849188d2b05366a11303499b9d584635a149066520d466062f9a2942448f885ca4891ccd4847b4d3157))
(br 77
(br 161
(k 7 12 0x2a8d0660f0128a3c24b48f0cc5694498ce3c469a0080a0619c786ae321466ed05e6c8a19a7818c82d9acd85a00879942fa2009f5147d015453c5401804a20a190059b510087849780303d6c8c9313da2d22a28c2819031da1f1e689a3364f510d20fd1016d8b)
(k 8 10 0x17acd16415510ae3c2b039b056798f0ad2219b2bee782b591b53c8f0e65619b2bee78029132833012b144854d054cd26b79c330cb36cd0f0cab615c7856657dcf3542a49d78930a4699d685e913282f0fcd0423b0f23e148f0a99a4e8d391e26c0446a6ef63cac150540c1567beb28120a81807351407c880e7b07a480f08566442149a705e128b124ca2a279364f2482fb3281ff1ff66c3d6e440c19092ca2a1582a9316a23c85927f382173cf08517365604936619cfb62c398d01ff5d21498f35))
(br 101
(k 7 11 0x31175748a5c0497a88052f4b85e510c404247473091357b091a7350b2e5b62c8b1b5355c50a046b1646284dba219ff426e448eecc289b80483ecc4091b8bec5fe0c86e2191a7352f5b07d48d6f385610988535ad1a70d1599798a295e9108a2ff0ac191598d3979a8331be4b422988cc74468bec0c534df34e049151adfb35138f)
(br 93
(k 8 11 0x2ccc4bc2b6ad2459f4ab4c4b917e68a814c8ab89109d28a813d13446b9a933340513b32f6b0132fd115b4a2f9303c2f9a1884c1cf035ada2a3a021220ff8cbcf6645930974fb305e9c194ba29892601d5c4f468ad989be83283fcd53130933426ae499566d490745f9a1b4a46d14eccbc4c55441a6b491b39b05e569193009e7ad14f566a9200937fd68b2788d27df74fb3e71340143a70bc004bfa0a860287e5e079bdf6cd14c427e385f261a6b409079a745b4452351f66908a52090fb3138f)
(br 161
(k 7 11 0x2a0dc1c35b36b02a3a0201e0eed27c886450a4c1c4f46d98abe8ae148d71646c98aa88498a96832914d05d230bbbae715a12242b665e5388cda499b465a1598ac5ad8290a6cc8d931508b04e88043c9eda1ec0f1611407d10f29318f)
(k 8 11 0x2a851a8b66e122b736144dc6a92da03316b645c783c45ad88a358f7b05e53c8ad8431e3445fda722be83988076b15c04a20322e2f4522c5e6eb79a009f46b31c312fe809b94e2297f58e2ba2d1e1f41ca22bcf5a489234e2456cd60667b9e3c73829a544d64c2456e6c4da7e49b6b26c9b9132d382be70af3df64c51cd1ee054869d6c17853ee8a114a42b21a78f02910f0878834fe705e9c291082a9793457d31b3))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1093 : ClosedState 0 238 (0x40008c000000000000000000000000000, 0x2223fff10000000000000000000000000000) :=
(br 153
(br 97
(br 139
(k 6 9 0x3b3519aba124742e46121a889134b1745d5c512e826173104c135d49668a89acd15924893b0b9f65c2b8331723032492a4208c5c4d970b91)
(k 8 12 0x90bb2217048bd49452908a929a19f429242054ac44a6c88f22548e79c217049146c091312fda2697784974504a4ca97a15c6c4a2b8022a572b6a2b95a1b1504833092844f0b152844b0b572908c02837132e01c8838894b48ab851e937cc90b1b3c4035a2b2a1dd5c4944cb80377914d244ee19825cc772252d22ae37814166d2e667564b82fd619bc52cad22254d3be12d2f6616362a4262488241505c6419a584833579129cd))
(br 101
(k 7 12 0x64be2c3e88c252e0f4429b160c5524d0c4162c10cc81fa3e8284978e8918b244bc2f45886644897831af298f66a0fb5e3e47174e15e2f1f2322c5f9a1ecbc7b8b1098828732106b225f12122172e7302e2c192f4d0bc358b0d534024bf342509925f47c124ec7c0bec5fead358d575b)
(br 93
(k 7 10 0x4a5e0c45402a7a364424655271a1792e27f8c8989292212c9812260552e8a093104b4bcaa284b5709497d07024beb984999093320a00a7978483113525f65c3104262cd0115205310312449a715662738ae5415f454749124654b349898ada5179232a922c65495130124595497d0640ac68ae2f9103cd6b)
(k 8 12 0x11617524028a9880202f88031b2210922009dc6862bc414bc228d9d99e014b893e322624a0e0849401a485e4b1a74bb55a3b77c17ee0542e9cbb00f7c2f0a858d82a117527915ed01311d26c92c70a2937626e4405ac11a2405d3802df05829561b15c48a8e9e217fc1bdfbb00b5896558a862020a8cf25134c514cf78a493ec488188404f8a4e384b83e44840949df04b8b48c28255d026448c97136462478c192422d2cbaae7082bc94ee191150b077d))))
(br 157
(br 97
(k 7 11 0x913057ce4a8989a09490ff82123c0509ab493309e458f48e78eb95478640c8b92da87624654543b19854330af4a582a3a093d6cf230ccba2a2f1a05634118cd5c2a539a025cc4d049191e15e9012922790c13d3e247912218ad3ad4897b0a442669602414760489812fa3a048469a2b85485a45724432462d6b4b51b151731)
(br 93
(k 8 13 0x9525494262f48f274501f60a9d8922e4db3e465447e791e56271a0579d9e0f64d7a47ca9597a0ab0f83a7e7813cf2b220571a4e46c991a0922ca8984247867b42a69c2637e5cea7958fe10b84b8f450e42bb18c88a097ce4ff95027fca89c7c4c142525f4468a8645d2b47a9f239a0bc2f7d3f0fa2a17848124a825f6441c2988ca92f091b45fd4a8a8e8fa39812dad2038d35b4e3ea28217d34a443f0b6acbcf42f15617cf6ab6e6540489a09d1ed22a34ad95138f31)
(k 6 8 0x657457459c817398d11a269505cf4910f7d0641947958760c9182eda4b6a144fc26a28122608e2cf56c5a93424742f0f68afa4aa9e440ec48961d6d138f31)))
(br 161
(br 101
(k 8 14 0x19e01a3cac2d8ca4426adb4c244b11609268191609d137c80b3d22c9a6a0482f358b57c80c969be48b4bd1ed06473039500e34ad198121d024df27fd0df226a0fdc4d1bed458f310ca030902411b1d090a1795c8c0cca4a18c7da8ae092343119a283309a12628a8d4a97ffc404b9816b914978763344ab90b16048c4768519f48ca1886424858d10af64d19a2abed2c850973c65048668a0a478248f453119437c849064d134666f945192d0130a3322cac8fcf08b1e7891424c47476a68230b0c8485e8b6509c7a09450f7d)
(k 7 12 0x174a64401694cc248f19454328284da83305055942bc542c39998e90e8a85d988b42520ce3cae234d032f88ae38b315cf0561655f427845279984d2822c782a9e161be48a0bfd3ccca463a86ec669a36543762b854278a8251e0e172a620967d01c8a3f3c57479584901c78161262255437605ff17f73c6218d9d383aa24aae8580bb333158d))
(k 7 11 0xa228813a68f8d03a5e2db4c241ea6824a769d78950cd153f2134d47a36018f69cbe3cc42f02b352f8f01b87cb7e5412d3842366a3a04b4e084c46cd56c108dba27a0c819109792a3cd49ca10c624ca05e54674ed4e10b9940f0949266310949231d14522c1202474bc098f3d11f86048125e42c78eca850dab995cb523d37d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1104 : ClosedState 0 238 (0x8c002000000000000000000000000, 0x7fff10000000000000000000000000000) :=
(br 134
(k 8 11 0x76c237ae402a4c8c7832b9488920f3b0905c1547d28828f314a22b260a9056c01878058f6f09e0a0a8ec3d44251c2ea084b3b30896bb2e1ad2cb693150540a82a0a960a81dc82a09622fe81853c41e664e289369f07bb49e960a8440cec24340aa3c1ce6105751ede05544820893ae641190907a2a09290c28291144320653d2c545492cc45b1e8cc783102b79445125a3c3c7f19092d2446104a0817f99c780f2f9490409c515a513)
(br 94
(k 7 12 0x1666ae0c7a16b0e8f44c048e9d8a80b4b17fc152d073192306466176848d5c5c06807ec0897b232467672198be17fc5b3e1989dcc787f0b089dc851d802720e09672a60fdec1666ae0121f420043cbe7a2a2e9b2811501f64b2040d5c0905d84733201e12037a1dd6323ae8b8920ba39c85a508be405d0e1aad8e0ff26797ee842dc78103072391)
(br 74
(k 7 12 0x6f412886f2e1385631138f124014f0058411999440c61019bc8839185da4e499843139a5828ad4524a24ee5c340ae8672820ab12832e12e078941064da96af607122381e00606d40c1c8c35998671203ad44d998036a0646af222e1e8263706805330a266260d0303516b42704ccc510d2d0bf03421b8342c03c0c8c6f8f00aae41514709)
(br 139
(k 7 10 0x8c479f2140123999383797049d825b98024672971700ef6008dc8e44230746b3e47a5c9c174365cec2e4e55d2e2e092babf230204c642a1bd042a2d8dc4b0d19049c86e270cc1a76179701f61c8aa324e024066212c130632271e47984932a88c0c1237912d)
(k 7 14 0xa81545c3b5cd063ff5c85cd53b4b231902d23271d8a9c872072463267c48392307d93815b91cc9c145517125125a85464ee5ca108c64911daf873192e42c3457398740f234708505a587826392fc030f916f01a7232078aa722e076666e550bf3b4b2e44e3b07d86cb832390221d271501999fefe224e1d3b512d09)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1109 : ClosedState 0 238 (0x2000008c000000000000000000000000000, 0x7fff10002000000000000000000000000) :=
(br 81
(br 144
(k 7 12 0x490650a4e0454d2335c2807f43246b693054af19298105419370646e4985dfed08a722491614291788c82337a0229a0a3710414f5a88a9ea758460a5a118a68616ec41df9da2e06efcdc9314898820a904a42920f5d08821045d35142f052a22a060b6463e4104d4464137761b136c205132d04c5544d909d17292d4d1175)
(br 114
(k 6 8 0xb944722881741395d00abf1e0530a0201a882f851c8b8520b4dc45d644750eb420b78f8b12493797)
(k 8 13 0x2163c5f9102a858f45029b9191c8324b2fc886e5d9723c7209b087206144550a371ca48ea22054b647bfdb80cf279b0ce672337e0e613198f0ea32728a00944053abc897bb00851117561003223acb9b91e30a3c8f7fb7608ba8f79144cf00c88180191005d4e4666e2c04482c20648c2233c662d765c44ae99e008c81fdcd93626eac27681f89f73b7ac752fcba03366f222f4524606542f6a514a08ba14f98912d0015d2320c485a89618ccd8325d738b3917)))
(br 101
(k 7 11 0x1208f1c77228f05f611f98911f3b073021fd4903717350e81297c123516408491d684b88a120a764880a128f850249103750772297372d08a0d6f025442e9c825222e8e22c827217c784611e38ee4446835842b1dae88d350f9bcbc485a0248e047b0f702e7166391e8322f1ce6f6012175baf1ea2e399931c7ec389231f0578ffc7cfca4024ed44838f2f19)
(br 77
(br 103
(k 7 12 0x392308ad8ba3999038f814f5e324672970d1772e08932071f5d0463e342743f5e0707e648c5a834b4074c8f88817efb5763ed6122b512d63b57624aefacad752645c2404a4cb91a6832150a29a2ead468f6a38bc88490cc6c78239da885a2307375c22d1f2845a06915d25d4741092f)
(k 7 12 0x769a02a825e2089723209da6b3fc119d9a2838e134ecd4045d40bc88bb2e4b89b679c8b8c91ad82f3501c7509234101685c8ce464038b936441726892192bc45865c0e524338e1248a0a390cd79e2bb350644d4575093b1f08a11c0848756312f5e7583012eacf25cdfe025d59ea6761a25c1276193ac6897231c849973b4d93))
(k 8 12 0x24048648d6c05ce45e320c849d832520c832722851432120ca440d5c0341c5e13261d4471617a0850bad6ab962a115a478e7609b8e8123ab98e11ecc09a12f18f429a826496736c30988d4d84f24bbd1c78b18e3e2f25e34472740e1f8109224c7a14d3b6b31c459345e4fbcf0121dcbe09aeec268242e6f923c128a8f0a6889a8a0260d86269dc08371ddd87702758d9335))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1116 : ClosedState 0 238 (0x8c020000000000000000000000000, 0x207fff10002000000000000000000000000) :=
(br 132
(k 7 12 0xa20a1a9582f351ec288a53979889e56f38334e0154418c9aec565da7c25bc4f048c9a8096f0ac12328a8e198c55a064625e8a2689c0598864bcc718c89e8090a03e4c403190ca6632d780e194cc74bc14851028d0331915f)
(br 142
(k 8 13 0x2789e05864ca121a07a380323ba8390d0e404470161a12eb5bce012ce0f0058666c245f69e7fd26c9f07848274f0ffb9d1c23828c405e711c1602b287feecd4184ffa1e07fc10425943f0b104645f69e0c62c6541bb10405ba9b40b8513c662c04f43ab08025721491318b03086020d4905e8b4f22c04390d19122970ca78055dbb0329e1aca2b84da1a6994190286a0a2d1e9c3ab081e1203b1b092f0c62c910496818ba094922c128e018822f09655f)
(k 8 14 0x3142b285f73118bc240f504e5220205ce40bb281142d745d2317398b02e2185c8c7c178b328c857178b45c3a191184816570c8c7188595c0b9897dc8761c8ec646129d3c3d010ec3b4d372fa5bb82e1b85f78e409883e7647223b80e77930ba05f64f937891744d37071840d1ba6bb858452b4dc2d5c1bae87e270d230daae0735e1a0793dd41d536b4dc2c06bc8e48c68ab514095f1b9da581609a6e17120dc2db45ac59863e4604934ec6c0ad776d4d17594ec370b434398b23a7975b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1119 : ClosedState 0 238 (0x8c000000000000000000000000000, 0x207fff10022000000000000000000000000) :=
(br 93
(br 132
(br 145
(k 7 12 0x67a48640315ee612588491daf1cecf49b9650500d1a09124de03650242916ac54d120063612320fb009e75987b3c65048cf68034d20c24c52c5bcb11965052f0244d04f984d46819880a588487a096f65910f46fe91c2409328a4afded0b9a565269d6121e824df2588b1a5178487eca4d0fcd653dba21ef76ca4d0361e1901f60a123e4e8d6e6018d13)
(k 7 10 0x1e0fc24d69e1ffb30de9a65126369c2b27934ca0667e342709e4e1ff73849a81e049be4199b00a12194f064571a2617f5ce2711a4ee7ad13c2f48948a231104c318a6cb64534f43d08fc29b291448e9a4d92d262b8d1301))
(br 142
(br 145
(k 7 10 0xa95c0198976265e0880a825b81456ae2e2b83e229a00c22c21a0ab280d0dba81b1507b1fcc410a88e16e197c180f2f035d40aca07e5e1fabf5bf235e38061b078630f49e71ac34ec1f978d7da044aeda11cfcbcd7a20d1ac37c8ffa36014fd5adac71f1309)
(br 161
(k 8 11 0x2d03c6a2d1913461192e8886f612e80ca7979341504056da7e524d0222b3f2f1b58e3e48d2ab82d034447c3d234054f3f2f0fc7a521741d7e1682b28a8824f8c83fed03a4105f65a9e1ff1ce9fe20a3449c3c1514a3a6b0b54a014a74ba24e8202c4e5a2202ff356b02ff352709b17f9a8ba53d13f2f47023d28325a4e822ccfc2d015368e4e17f9783a16938a89a1f9781e3e07e4f369d2c4cfd05064162ff2d117509)
(k 7 12 0xf1367b76c20f6ece70f09195da6292d3632828bec17d89c1f8bec4e7a7fd07e2fb0fc9c3293986651bb30ff808abc89bd2e26cb4ae334e9e09c24049ad3c150124e04b2979a87fc04a7f391a65a74715c5a0f39c4e821389bcf5a0c84416a78a904f4044f83c9f0627b28d736048fcd64b85413cec14677509ade726c6201b283902a0856b416ab8546f02a087ea597d1a70d)))
(br 157
(k 6 9 0x1b8f504440b9b8823d273929c3b4db1cdcc75f07d1a9b130ed5a3d1351a264e1d876131705a2e5e098de34414d1191)
(k 8 13 0x1621208e445c320fcb8ca370df9d10f9670212be0a86432af8481e05e94466e14809b914ac4bc295711afc881309ae603e496c52f0aaf848e818327384f6526898485e4d01d8fdfcb8658a11f2bf2d17093702409ab134ca00b57ce123ebe0482f84dc88c2f8496c88090bdc8123aca0605a5e1f4f04c24be02f722d2f30c763e6e0ed843779468b1025e70ce61f8c537093b1f9710522078765a129a0653c4dd385a7ac20325a7ae713c4c249b0793c02d6f392617414fe9c991f8ea0f09130d03d2d613b46b1f8680fb1f095f654b11))))
(br 133
(br 142
(br 81
(k 7 11 0x28cc5809c8224107e5a52088b811414d1760109df85c40fb8334e865d98e02318644e6e2d84139ff41b023364f760796617d8daf822208441137ce8852410c679d49688cd82208d682fdb3a6cfc089be576598fec6c7c4c243f25c320cbdad8022793116092d038fc3a521486504c1024749a014b5b437814125b3a00cb496972747c5204cbfa031d15114f)
(k 8 12 0xaf5a2cc7c8b0ed5db45997c9d38031f15c57096d0473f2f935f11c1149a7811e30380c2a16c46b41149d9d380881c89041f1510a5e4e9345e3464cb4151f11091327006b604434240d1bf62d8246d3c4706c1b172b434279ecc169789f22137a4670196ab8609fa7982c31614d0a5e14d3456ae2585c3a23879265b2b9688848985916025b4ec6d410130913a1909c302fb53a79fb6829e18489e037362fce133f0b570af1a6507582120382c3ac18b9335))
(br 102
(br 81
(k 7 10 0x1c85408c7cf716041a713611053d94641352ddc258fa2c09b0c7c5c8c4d32a0c882694ecb760becca1ec214e3f164d371344d1b08c6111a74f9720c114d24deead13c264e822b4223e09d3d041188a6a581e11a6818131f045050241832829e14c8c23114d1b09)
(k 8 12 0x25cc8d14095f59804b9b1c8eb47c1184a44659725d4e5f196d498092586d3c022c16561970cac3222452e9e6519a7023209c8c8a70d27cb8464113e5c4165045342514191842f2220882ca08ea6463148c4534244c9c390b51627b28c809888b8641d0c81105b5ae69a46961206e3e4d137a52c0dd2ddc461e09b366e079344c5e444509b0dad3709e8a0c71345ff361b5a6e9613d144e9b47c1e4d371b970b))
(k 7 11 0x24d147a82724989a26209ec880ecbc9a12063a03e4d139112c131869cfd26ca09ebb650d80d144d0821f6526a589a06261209e6101899266f229711426598b117f8387c9a960b45fe5f8f83c294d1b090b02e22e6c171f6105c29034f91003a7310c8414b616509d2904c014f30a0c8a689a04d340c0f04d044ea089d13294d1b093d11)))
(br 85
(k 8 13 0xc50243791170c82dc5b28e432090375d268b89b370f910301756c5e2ce405ced0fd11313d366f22020084f0fb3012ae27a364cd419024b61e26148fd4a04cd6270f090256d163c05ce79c49c5936ae6a03c8b35194289a8872090ae8b39190219cd6f39143126eb4d60c8becde5c32c58723211864240559856b3aec1514ad2b45f66b09a4f905379708a379714c0c95a0a26da8565114b005ff5e2262856506473c58b81b918bb59c81845a29c80810e5d5d167225ce4472787285090ffd988518c587687c28480f091913510d)
(br 81
(k 8 12 0x488b67e024ca0a04c8b586e049226eb62ea88da8929cd62a0600cc4ce490a45ff3587c7829b31f8466d429238ed703da0148fa06440dac1507f561fdf110152e0fc88810fb0b2ad8931ae1534110bd0594c51fa1449dc8cc58264285644a63f3c679f8cad64788609630251e06098881b13651f009848271e2fb2ff8090304e3cfc47e7b1c8513ec75e8e389b5f688f2fe92e0184a3c5f68b7610b1615511c24d218284c2f0c4320313ed8f174ed4d0dcba08e842631fb4c40d0c5d179101)
(k 7 12 0xf8f0cadaa224e3c4f5124c1d9785482a21ff350641904818044288819024acbd063d140c8189a024286416b45b50a225a81c0bac65f0a1a8c69fd16d09410b49304978aa886d110094527b6a089e8d938f1323c1542a8815510d064728f8d06f415148926858f4d0fc3b20d282a2e87c985d515b65a7)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1134 : ClosedState 0 238 (0x40004c000010000000000000000000000, 0x1fff90000000000000000000000000000) :=
(br 152
(br 129
(br 84
(k 7 12 0x8d2857c551897d1a3ff16ebfd2ec6e672340fcc033d4cf971e3234bf52285145f46818aa8d7107ce480b5106cc44297ec3eaa49adc5fb0fc688ba14aa4d7f14493d42d5c079c49cbe511360671555d)
(k 8 12 0x11a2d6a45c67cb1141e1bc69391aaf648ae67c98b803e6340ce224e5d149c0b1edc72c03c9d42c6508a237274511a8b2708d27d5549472dc6678c3912606be4cd48be38dae28e22045c35cb31197e213878922e7265afbd81e0783ec49b88e293eb1716ae3972e864986e0bf275ece0a3c41ea24082c4f1a26578e3c6449c59c5f03cb5d1b52649e49261c416a2da26189c4ab3882862976d2040f262e1441339451c449390102c3e35098784539174491f0f18a0fb378d2741))
(br 137
(br 156
(k 7 11 0xdede2419e26dc0792448bfd4b7d509f62fb3ca11af8e380469b3b2e04850de348d352767c871ed0b73369c49a74265b8b391a6e099f40fbced115f45f0087a9a959c5159c33db84578b3958ce37c50a4ceb7038df3)
(k 7 11 0x26173e8926e18ccf56314b99222939a8f69704e844f710f6728a4d96f1a07cbc628403dd173e87a019a80ae392279147121524031bc6f68712480806378d2fd91b5a03f426350de347c9d04711c42fd87d6e063883e72438da91a6e188d4d6078a7aab978d61baec0649b38e2270ce6b260f9c924c4eae009f435396317ccb0132cc452648cfca6af69719))
(br 145
(k 7 13 0x95a10f6860643a54640334d250e058bc375d938d16e338b8c85e4501524dc498ffc03e47fef619a08c93db38c92a332f033101ec3d560e3fcb34a18063234b250401e49935255e29791a6719e042fa13b42f673f5d71)
(k 8 13 0x13e13878042700c5213a18983203a60098c0633c04672c17feec0396c7c2f659f8780e5d9fc2976b2d312f0a0f03f45e130821e6a4ee20921969d30d3a66e1a40406193ac5e6fc990e6d3545cb1e201172146b961fb48558ebd6a41bc56497b89887693a28ba26285ac1765d249cdc2724c412e939b88209cd5744f4c2ea288b0e24d14c42ec989917974d49c4f2c1309c244b939b8f61aa5c9ccb25c9f978c01824ce2e690052e264bf61f67274106f521be2b24bc69658cbb716dcc37970080ad6fcaefd17db553e3767275d718d))))
(br 148
(br 143
(br 162
(k 7 11 0xab17e4e2493b90ab3d35af86743358ea9813013a82fb4711cd3d534ccb1d17d8452fdd90602d60f90cb1d698bec133aa89766580b597e72469e49a6a6ae1c401cb6b32d2b0e29ad85f1ad58055f53d3770048e6489b0fcb8cbf2659a6efdf317d83507ca0c5b0eacb349ae9f9ea814cd72d6c69014d74ddc5f348d4b632cd4055f0b9a74c0ffd4dcaef1d437b)
(k 8 13 0x14e1c53d314dacc921da66ff0fc855ba8362fa6099d435cb872d55405ddf4df7943e9573c8e0f62da641b3f2c04e312e0a00f183fc564bf09c26ff17d8a672996a72e32c05bf92d65094c14f4e9c471b1a453cb019721c0bf42405ed0c74a1298a6ae5bb84cb43971a675ab3554ddc048150c2e21db8ce04ea8028602bbc1bdad8013e8ea9eef91e2670fc8ebc60990c15dc755751))
(br 137
(br 171
(k 7 10 0x69ec8fcd39b0267ad31989d145f3a9d61349e9c08af3ab2facc7509787a811989c4c7c410e97c34e0c142f81ba92e5fcbeb0cd96d39305f2f120874835f2fab09f2c726c41f6a6d5fa63c09f942007db060a2f0028a261fd0ea8a1f870012fc182803839f0dcc90375ab35)
(k 7 11 0x876f826721a992825f2843f20fe6d0e13be9be5ac2b2e8b7319be544f11f57c4d9f86b0e6f921c7b9b2fc8181b318b8ac3d5d33c369b030fc948131160d644181cf80a67c0e0cfc27dad4c73f0b30695abf70156a921e82b9f035ac382eeaf68ba459cf19566e01f92fccf81cd8082e01524291b5d124dc768dc1fa937d97))
(k 7 12 0x99c2059c0d7c01470d60619df40110e0f9430bc266989d0e6ace06ea2f80343a181b356775254cb4ac380da887289486abba880f903431443a0c6a23fd07e755c643da90e1315cef99b0301472b05171b549)))
(br 136
(br 137
(k 7 10 0x279f413f48d07df18cb1d32d6c8d234dfa0fbf3373b446f09b86e1b86eb7e6ee1e81c6e820c53c678c6b51c5df99bf18b8591d1641c37e30dc371df305fefa8396ddc4f3e8926e820a1976fdae32ec36c5371c40a1f90dc37050dc1bf98e22ca483fc177c2841fe0ace38e58e8e6cb0dd9e4fd2841fe004dc718df35b5d)
(k 8 13 0x7f943d62e85e34a3238de98471703fca1eb1763421d191c6c21d18eb434707dad8cf13d1843079385c4307da3c3906170288e0902f9812048795204fda8e0fb392d4150c04fa0dc040582867ae85beaf90e7dcb2145d234dd6c02e39a196861b8285c71238de98435f65807dddb880fb0da3ad8be65927a68f0e798e247e311ce28601f63ff3b94cd3c9051da8e0eb8b49a624eb51ce22e1cb5bc6239c50c7153cb0125596d37d31))
(br 144
(br 143
(k 7 11 0xfa06c745c070e81707d8c5ad0101f6c51be5e31a6711b4132ce216d0ef7da23a1c45030e50ffc75ec06b43aa280c693a86b968e34b88da18008e96c5fa0083fc011ecae8a0fb01f63891c6cfb06008b632c5fa02f6861d46c65a1809f43ab2d148e2db883ef140d44577c90acf907d83e41d075ed0c198f6a91d01f30353)
(k 8 12 0x234036b0048d07d8675317d0c0f4c1b51baa6a11baa6ace468c65dd501358be86b618fcc8d5d16ac686a231806e7338e238b1814054c00ab8e24763410071a475d0e36a1a5c46e0f474349142ea5f3885d09a88eb0e6a17e1c411c5756dcc174fd447587290179600a07e605a0906babe14406a62881e06bae2d61b97c3a83ee1c0597d6d0e363a80a755f03007d89e299601e5f9f303fc2fd135d5143cd))
(br 156
(k 7 11 0x10e28d191c3723a8d24142d6be16144d45080dad0ebe679a00c5c035f21c00898199a8e17d1a67130dc5c0b426aaa018b64681a3806be46a8d44712f86a73472b0e68ea3491f4013e8e8e2b6239c547340199c6e4e17ee0c1c46f1a4f8e3d54c4c4699cd45f46b5d099227735541)
(br 160
(k 6 10 0x238b6620ffd0c2723403316b092310fc90cd537ea888e491c4c56ddc0101892a27d0751c7ab59eab6648e989788e3a98831a306342ea01ca25631477716c757d288b662472f57)
(k 8 12 0xa11d1c859553141ff83e57c79e283ff07c9881801631dfe518c47ff8aa21540c6b146c74aa2156b5420627b92e23a8229572f5c500103e474aca2548be3107c81e49787aaa8193a016eff6bf5512756ddc470c48e16402625f0bc3ff47031d009b88f56ab8bb81af82957c7fe6a803eaee0662d6006e2be1b80d1c1b1c404692f8198ad83ff13ced47c512a1318ea8a318b5fabba88be13a38a3511cccfd47631a601310051c38daa8c134751c54143)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1152 : ClosedState 0 238 (0x240004c010000000000000000000000000, 0x1fff90000010000000000000000000000) :=
(br 132
(k 8 11 0x695f0e60a125e8fe7767190b20a06c736359030151614b18caa80f90499245bf9dc647483e43883a0f905c90e20aee066234826091e20a629e026c60ab204d86c61884c1363548280c8879979a62c3139815dc3109faef038711d348bf24145e955641d312ccaafae62943a3ff01fa4477f8b07c8e23ec18a2590a6371c4da897afb422ddfc524da36f44c0995564557d73632b)
(br 140
(k 8 13 0x518dccd3345f631865165687e66f1c63028270c090cc0c4c63324c6a90503389a6c040c01ab93613054f0134dbfab9b9386e368c76e53031366e189d617e8995d529e0a052e29e09819583a8800dc41c073d2919867032f551a4715984683d189e197f270b3a46183bb80385d18655335576d5b053090172455d0839e8012344c364e025fdc409b3a36f42c711fc9ca53169d3)
(k 8 11 0x2b7d2a8623b898560f904ea42b635113c062db386abd650feae2be9813631d2b0579b37084c92bcd81852fa02a2cc6576755145a62bad9928b1d311906329511a74cbd650162ba5b9944419b8e62efb9a69874c42419a160e8e190480504f48ef731ee07c9882bb812c61368e56cd084c40474030740bf4063bde0a1585e5f931986ef16319fc240160307c82a78620202e6c62560ea21dcc40c475fc1d77142ab1d63ef1d2a67f09166558c68474710b07d343)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1155 : ClosedState 0 238 (0x40004c010000000000000000000000000, 0x21fff90000010000000000000000000000) :=
(br 113
(br 97
(k 7 12 0x97532349c1fe444e4a4889e5e24cc33c88cf5e4881225015e9232f1a1625c8d13d112e25d93644cbd2f8fe5e80765545eec9882e4809842ab25675f4691c4731af192254baa91cc91cac9672505e5e349c749711c4e1281b471bcbe1c492e4baf849974706e019731a569)
(br 142
(k 7 13 0x47632d494592f8c40947c3f3d29c9050cc8d51858931d3681e3dc6c1f462e827351a17a200a3e5392261938629839486483949e9b4a303d9a18c063402a7d18385c881f0dc091280c699812025a907018d01e8c2c9c0498c4a023baf8528e3169)
(br 137
(k 8 12 0x1be171d102071f0740e3f3d186dd210e98e811f0051dc93d17186fe2ee841b82e183825073d9129059891865fb1f912348d0de7c7c9ccc12f988d252b2142f4ae343d850fefb812f2c2db81587f634a13949e140fe9a8ba193941fd253f451566a00cccfd6419ef403335f27c7e0c9744a22bb5460bee02095146e2f49d2614339fa8d362e864519e82d5acef827d9f0c942d77c61f2b392c48e6558bb1a13b3929587a07325bfe0de7cbe27d9d649fa62966d4892057a1fd28cb38fee0a01806b25d27cba773f98e35c967191f2f)
(br 132
(k 8 12 0x491be1f2f1242c06440792da80b02c4e8a5ea5d46011f490012b2f0560fe97fb809fa7283e59cacbd148908ace012b1c8f92c6856214bcd3ee158019f49df04c576e8e07c14f339979a4050dfed73692f40207db83e8d769159cbc945b859eeb72f19c25011f910cc46f28ce1fd0b3481bbd008f89af8e50ac0fb70377a8a4291b7bee1fd114495f078077cbc03fb876edf6931)
(br 102
(k 6 11 0x5a91c2388fbe3b260965c2483c88731704803239a057f8fdcfdc051baf1dcf707915f09473170943e4e12c060f231a16112e6ba910c8be429882835b52368c5931252f)
(k 8 11 0xbe6f989ee0f1cd64735f0560f89b9c6ae88e3100f95482afa18623204f4405c90620a5e07c3722d9c0e17220582fdf0fc8e6869df47024ba6683e4094505f20b025247e349c040ffe245eb50370be507dcc4480f92be50f97c681f37d7ab36a2cc5ce52c8b3be5e62648922e90816cf5e558067e4087d56ce5ebe1499c670fe8ce07d82b2f0fea296417b38a47e3474085cc7a578be8dc91f292bd23261c8020f9101e67915f07c15fbc886e1cd489c6858a32befa46f988161f5f053a4b57f2b2f0725))))))
(br 137
(br 93
(k 8 12 0x1663a2e8e40ae60948102cb8e90ae6298051cb997f5563e1be4a33cbc4845251165c7459c28455fdf7300a735f0dc073e3e5fb7d0a62d3d14c532fd8f92e2a5656e4a028ba4a33cb97ee26447aa24377f6b126ab251d05f21281432335cd777c191fc30f407db7c52061288a0a2e8cb39f979ca12a888a6a144ac6f1a168d4b7e522d444fde9ac217345851242b8d1ad14030c9764249010926e019ea17cb38ffe7c7c5719c673797d327)
(br 103
(k 7 10 0x6a325fef47c913347f927a19a7bbe649ccc95334626f4f53981c490927ddf72db916249dac14d09ccab2359b426a157423a5088b035aece19aef48d22437e773065ac129ccac3ea2829be337a08afa16a4abe439be96a93be07b7272f)
(k 8 12 0x1e80fea486542d60074905910493d055d18837c3e0792d600792d63e8ee989c19f252fa67a32a61a27a234c31fd1bd13b58d633c6e5fb910140e1f77c7231dac620e4a014de5f4425cdc749f4c1bb4459df0fde97c483236442cd450f91a27a2129b2321c83a322e1ac628a004b262060e87c846b19c423a320b920a16710e99e867196b910c9211d4991ad64e077038f0bd452c8192988cecd07e34dc0fcd81f2287f459ab67192f35)))
(br 129
(k 8 12 0x13472886505a89296e063039b01df094023e328025d0b51912348d272364c098d65e27250df0b2707dbed604b2f27a723122881e01916d372451a0bc9431928a2bb22da4883a17a25ac96f6144d91e01130b1b51c2724c04c1db459930beb02d7a57b681689932242d6d2745251261605c796c0b5eb592212d7e981600ef8da3e12e993a49c807c8184c2f4300f9892245c94250dbea0669a48257f3b85ec992e2c48282fadc0e3cb6513c5ac3dd39131)
(br 141
(k 8 12 0x8917856e71e0b812267d1d0adda24b48b62e009431f2224b342924e5f3c9312e73ad6de70645766fa013ca00a28e88ae55b0c68ab78f0a56e1b58c04094351130b00c2f5101626910622be52f8f0128bd10b9f45e3b7a234025625df43701f727c020dc07df7c5d0ca3ce75384df46d72b7c06dc2e819f40921e691e568a0ac26024682d0b7a04cacd40903a1a89382465e24dc44c88c826693912e4e661f474936931d3)
(br 145
(k 7 11 0xf64c0c92996f4490e64c285ac4c6b49331243993d30731e2287c7433428e5ada77b1a0027d0b1a9b976bd0e6b6510848a038fbe85c28095103e92657d33cd0bc1a978e853036b0df93178396c93178e9425e87f4261737c810fec89a5acf4128e806d628889036b8f330ab108ed784c2e0055303d5884f64425f0c81938969d331)
(br 101
(k 8 11 0x178e89cd40f8e8c5850f939b80f1f076144c1bef8da3e35010e46fa60ad44857d0f78502c3e8afa6e3e892453902c8a6e039a0e71e561984a4939011f59e28b3e143380c94033300f925892b0244525391305e3a648bdada60044a8a1a802663e0489545a64e6f1a0bc021372c787d453f1a22642be845d0c2819c9352f1d0048d371030a04c6899922f2274515ac68c481297649e87d531dd331)
(k 7 11 0x26d612b3849259703eb74bc2e684bc4a85acc405f22622a493827254895a351393244df0dc7df45d318420aa39a084744bc4b587a7e620212e6e4e0092e6f26004ac490924a26727384ace49808932524cb9bc687d451087a69c71267a69cf244d376296ad66a13309e8dbb2fcae14d1414130233130533df52ac8429828945397890131d3)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1169 : ClosedState 0 238 (0x40004c001000000000000000000000000, 0x1fff90010010000000000000000000000) :=
(br 97
(br 93
(k 7 9 0x48b5891551fa1b9055b9a11ea4bd0aa8f82d4c4baa8915518b5d289753395fc653a8268e4baadc9389112c38a18d1311d245d0977235910bf7235195514cde2505fb90391007723519317b)
(k 8 12 0x14223d599c6b3d89e34d215654842b0d91c5cca8097243facef6aa1722fda59ec976b555319047ab7729654910cbd8177b4c86f6977156d200a1fdc97b190470090ca8c9197b91350b935190fa32029943203916b5331284a10b0631325dc82fa483c8ca862d2348424e238aa43226a1880b8d1889922be17432f6aa0c9740389c8a3d79420cbd8a1b928645ac25e858e92130b533902b776f1a4130b18c508d794ac62f63229a84006ee636627690644218af453292b5426a06f61fc9c8dbd0b9175))
(br 85
(br 133
(k 7 11 0x22a5e692217a440953cd5104c4b3ee684689d994742519366adb220e074bb95a899afade0926c0313328c89e098fece6e1a82f953334ad518a627f49acde380c8938596f0497a3204e68a304c366a4e28c6a0e274d5dc350644dfdb407e39948d13bd915b)
(k 7 10 0x91672444ade4f7a04ef4e4508b92989c9b59985b372f80300d7c73016b33cd06fcd3504db4369381df45d04c654403e44d403c893a244dc33aaeedab68e07825138d09c922516c011283c89c80e170a2ee4e1b944b606c7e275106efe37a741c9d775b0f18e4e4d87205130701916da3))
(br 91
(k 6 8 0x51350179aada3ca849124dc9c6b311725127473301dd94d5b56c1948c38357706594130dc51137f2e4ee0181337512d35912775)
(k 8 12 0x17c3fbd00bf5e323f0f7aa61227f46da0171f0640ca98b645b61e042a9f8e6488647c51c8b6c3deba848bab681cd63341931bd2868c1914cf60b40db645d61c179286eba3ac88d96b1f83bee40dee1c6554d42eb980ffe86e499731f1b46d7d284a15309772f62386453168197aa9f8488640fe43f1ffc881dc8535c819abd809c8bab68a65ca585fa100d1d75ce1c5097956b34a8bf4372064bca1b9536b33))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1175 : ClosedState 0 238 (0x40004c100000000000000000000000000, 0x1fff90011010000000000000000000000) :=
(br 82
(br 148
(k 7 13 0x129b97a01218185e7287dad9c36e5895434bb881f7142deda81a9be4861fdb42135012b4704c024311e7d2b32deba870b8f957e71b8417e81fe0ab2018561337e83fecb37c8e2354297e6f4bb97042e2109a808d6210cbbe2bc3fa21359367550847a23ca8d637b7e54476fb4b892695192e240b6b4e583f6b3d8df6b533681221350fe1fe4b5c2de8421b72c8f71697531)
(br 68
(k 6 9 0x5e669e818de829f4bd059c4bc2fb89be6396d60fe97353708e07fe0601dfcb196069700c24863140f90301f22d4505bd3193)
(br 113
(k 8 12 0x188adbc13ce8f6564a12bcce39d1587f5f0512f3a2be54b1fc03e4141c69ef0d621ef1d4af950c1b85c0107fa37516f9d11c3af286951e9432b01e012f564ea69310c9030feaf81ff9a2afbc31a7244f93cc86109a4afa54415dc01b789425ef08e0198a18957f252b00187f5dc648183e57c006ae54756fb49882978ea234d226be2895403218060a620210ca28fb1447fa17d0c0351f317c152434efa7407f7bd3a3fd06917b3e280fcc229880f95f05252348e228d2ea109a41f243115acc4348d3921ff83e41ffe296a8d63512b8f)
(k 8 13 0x12bbe812381fe8ab3a2b218219d15a5f28562a82bb92a5e0bb2c866592a210577084471324f2e3c5e626a13a177a09643cd0b2134ba96aa3025d4114a259472b2f596621084256eb1e0ea316f9d1f40147219587566a8865757d2f4ea620aeeda09c941392959460b3a8177a4ab740e3f92eefb9d0ea13e63e9d4af952c0515bbca3239d457ca862f44723ed0fbc08f2bcb8ac93f9597aa10fa5f07cb282c14bc2c80cc45f2551caa92519549455085d45e87f48651472b8f85))))
(br 91
(k 8 12 0x2440c9897956218e20a62245c4053135771c471313e9f862248c5c431389786217d24033117c95c5cc18b89f831b911c011897c5ca480d1dc4317573ad8f06e1cc952277172031ee31a3791f7251470ff22244040c89c7bd8389bfd8602517723dcdd49c310b37603fa6fa50b386511876e06ee0239803911443f1f4a144041628805c303c7775f716b0328e3917277476d036a3dcca80119172da3547cb311b4ca2ccd44c811e847773531755b)
(br 85
(br 133
(k 6 9 0xcd1b59a42005c37730cbd441315c7de8afbd032eeca1b5ec7b01f8e07b284ddef6440145c9137bdcd5b)
(k 8 12 0x122136b01fd03f56c776b0f16cd6920d83c25673f013a10be4ccc5b14ce447978e62f6b85bd0cc01bbb645b01a3cbef5c6340cc057aa20219bbbde9c8012bcdef5c56c659c8730394c5ebf0a18a27ca730146e5e66658ef222f716bcd032077d00e86a20e5243df295c7807c89a97207398390ceabbb6ada391a2886e3b87c8b68a28f16d1e9204e3c947b3bc89c8a28f2f5ae14129c84b1a005244b221d32a0e0282b0f91775171a3))
(k 8 12 0x7507031551d63dc4473a9549c353963c313a84a1901aa9f4fc7d2a9ca46969293debd800a43e9c32f51124631e1e86ab97b0e9bd3fe18fcbc2bc5e4a97c373550926e752387d24dea5c479691e42e6aa4e6613871239549c7d11c9e3dcc23d7ad4b9c3139786a10ce4109a95f283fcdb91e5505b9244a38f9d079519a0998de866bd5f1ea0665a300c276fa49942f195511ea503e481ff83e52e1bdcb9217e0577d20f2224938815f1778e2fc09f84fb352f716b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1183 : ClosedState 0 238 (0x40004c000001000000000000000000000, 0x1fff90111010000000000000000000000) :=
(br 148
(br 152
(k 6 9 0x323c06ce5e8025f931c4a478b897da422e5807c81af8cef171853132c85bd0b326851640f92971b52f422b38ceb2019300eb38f8fdc43f352900f9e90a7243e95bf96e297b8555)
(k 8 15 0x31930d6f4cb692f44daab5c28626b28956492d49b033f55290c4aa0a262d229c914409f9c7bf8b6f618652aa0f603f364b4988ab221f92d16c1ecc5ae143886726fe1ad7a3ff24dfcbaa63a006d60b0e8a54c14e186b5e8a54c747fe14bd8bd4290652aaba5e8a5dfbc14bb80194aa89cb6f65a1c6f4590c77e4c18e5b497a37d55ae1420d540ca20ea066255062aa0ff1560c74a724147191f5e569116c1d290ab673e8edeba91e3f91e5b7b850e2d63dadb486ff3b81f22572d26bdc91d316f))
(br 132
(br 103
(k 7 10 0x1640511dbd74015640c1e80dcc0abaaa0153c3a8280ab2060287103ef44b7988860fc8629103831032ee4df88ede12d5440a3e43e452caf82a48fec90c4593e9427131050707f217624f7cae63e8e31a325c4c476d781d1dbcaccb0e93d8198d1867bd16467453124af82d4505a0a9226c9fab5035514ebb2296be26234c68d6aa00cce8ab75f7125)
(k 7 12 0xe37a0b54d121be62022af7d7cb93782b12f6a7f7e35c64c030fe4ef6f0be8d712516653312d33006afbd0e656ea2483cea1282bfd9c96f63401dac7683bfc981287f4258d67bd5f7124ccc2c33224cb47313a88e0e8027e622397c031e98e5b8b48128191c0315892249ec0c1554cc02c8816472b752f43d01fa91c7303d08de2504a03a9052d3129))
(k 7 12 0x1de895b001a371933bc5a095c5acef5bbd1accc3f3583798c4adb4825ef005bfe90fe43595f28b7252fce48e561a27242fd6e4bde4a84fb1b89606059c41dac17a6a4512fc3f90507f232ccf6fca4a44b7ae817ec48aa92470d63f91281c0fe625dede2d037b850142380ae3922d3f0149219d082c01e4895c5ac7b1d4e20a3b8e2fe1abd958e9bf530729)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1188 : ClosedState 0 238 (0x40004c000000000000000000000000000, 0x1fff90111011000000000000000000000) :=
(br 80
(br 132
(br 91
(k 6 11 0x21951998af83b5be54e43d97243db8124359378dca98966352dcb210b7ca95a390e7d04d1c1eccc0c352131750931a472f8c40052634be471d4016f312171)
(br 94
(k 7 12 0x84cc0ac84cf741be0a62be014e4029ca491a5631a32146f39188ad1c050161425311244a5d390f1594693e774517c8663a352b55af1467218d1ccc2f828be5d85174e55402cb8de1a82bd98dc80600ddc433785a0af6620787d633d9dc7477352b75)
(k 7 12 0x38ca84e19bade86611cbf3e2bd72be0ae2188fa312b75211d4468af135f715b11cea422f809b8c6939f4eb7a161681d716b1c65424af83359550aa673f5e23847d92c1f6055f1c4be3882988922c9240cbaab72468b74f85a8a4aaa24a393815caa397c270865424d78724266aafa1ecc41d2b7585)))
(br 144
(k 7 12 0x928331be892638703b7a5f38928bd8d10a1f514def7341f734cc3eae7361472be2f87285ade6b880565003331d0750e3dad98a1cbdf285e6baa58751d1de3ffb92e44e75e50c59a713aabec34988279a5f3a9c80f94b817e8fe417e8be17e8183e401971ff82a18258507dcd33013033ee6c29c7cc2de69cae8096fb9a177a21c74cc07fedff333e96c5f38b5c28337d2953)
(k 7 12 0x2caaf42a8c4d4da02b890829dc89cdd5e7781484cc7119a6e420e292cdb90dc9c377dbd19b0e6616156bc4303aaaba2e04b6a8d7104b1acd372384b3737d75549c199b99abe01f6df33557d853244a11ccc29a4894e447318705c5d2982aa85d330cd4df4a40ceac36be0cc630e8e1326e5d257169)))
(br 76
(br 136
(k 8 12 0x1c46f7a951c46a6d211868f0dce23b7a248db221b4dc3739cd124be48c686b37cd715b0b21c475b69065aaa98c8e411eac74ab489a8676582a9988620b064d21706e59552bcc41475c44afa94c1f54d22aa3229892551b1540283946972b226e05c815e828d80aa62d81c01c391310495f18828aae7170966f22e313a618848aa8c8191d47989a847b0d546412232aa31d30672dac698c8ea9946da40862a30e8086291d314c32075741f3705557129)
(br 140
(br 94
(k 6 10 0xa6e2390c8033100dd46b0ff87a62fa8b883557e197f3920a729451e28e48da6ff6f0fc7536c38513dc32d002ba8e74c3f5e1878ed695710ac72053507)
(k 8 12 0x661c05ef16de80f7513acc7f6d28cea518c735756f06aea0bde3d83ad91e2730c7e6bcb002625f238449a81bac380cb79897c6f470ce0113cc414558d59c87011b55627d998b7baadb48ea190eaf669ef0e2b61ad7c6b12189acd22dbd8a34b1a9a48f0f4d786bf123f90bed6690c42f898d63c75188d56defbc14713f8e3d264ce83a8c7bebc1907f267d8ad31ef03357b0d4d24786a07de062ceb68fc9254dff12de1c42c18818ea31af3d48e6af60632bca50a568ca163b596607f4afb95358907d3))
(br 160
(k 7 11 0x8d34cd28e0d28ea33911cbd8d71490d3108a544217d34c1dbd148cba8d35ec497a217538c68420ee98a42969472b2f438ba9083de59a86a6d752904c57bdf499604fbad7bc93509f22bd12562bc15c724774ccb2ada69547102217b32c21e7ab7500242d3716931)
(br 168
(k 7 12 0xbd191a57c098a5d409a1dd56431babe958e2a334cbd20f4dc57d24389d6f4423a96441b8af81def07724674c03fd4c720c97dd4a554325acf77a3a9095e57b2cd4ea520672c3d8c885d4e2d21bfdea17dec9f23482fda98e8af1a46b5a4f901fea617cd23547f85fa86f7de0ac9fa430f4af558ea98fe40cb6ff8e83fc64388e9ec0c451be445008bf489f12bc9d331)
(k 7 12 0x1a524188190c0ea3a63a6292b07002a23a8c8ea392f40ee4e98a46554190528ea3390131dd334b8a481d1ae98a40e90843a35ecd413508ee98e21343b4875872f5666d1329ef2f4d20e88e1935d3c92b63)))))
(br 72
(br 132
(br 94
(k 7 10 0x4791d32442c913508fa61f4a946472844c2ebc0de8fa6f66fca87b35e58051d1420af7a6a61091cd4c41148f96625191e542482892060c414c65667aec0a4aab0a029e885ac8ae1c15d089806aa2854c7a219bc56057b3175)
(br 82
(k 7 12 0x710be31710be55204c414fb2b0a2a83105710c5d48411d5614ea0eb422fe958473ad7bd82156bad594202d5a99884a0943265e55257cbb0098828495f364c51a262f8561590c144313f5bcc5d5c74c6f804d3473102a72404c476efaf828d31aa391a16262f9468d01cb7193)
(k 8 14 0xb993016276b031a32a97c145f64c89f656149117c946b1ab183f909795738a5c8d7cb920c414317d97d315eb99305f18b8b5a5614313885f31ef1c45f310510643568be496569a849052fd0d7ce431388fa96158e41375188ea31ad298be418a384a31713507118818947fa218962472bfca00b460139155d40119d1a6a6b71106bf378946f3fc8ff46f39007ff8b795871bf530e221f10fc42be350531e9d37b)))
(k 8 13 0x4a7d93048ef8a3919d28ce3ca4a2599e059155950162737c7f322e56b850e223988c76fb58f4df95379110c08654dc63237212c9417431c43eca9887d12d2654de47974c2590c249c48f3b232a1e88606fcb13232ba60e2cd27ca59ca865194647851cb126e46a8dc6442d6c096742589e50b927cc48152c0dc622e13e72e2400b8926d327c82a1821e5c9843313e8433105d3531d245de0c50c2ab8c8828e4d3122e2d615402e23e0b5329))
(br 94
(k 7 9 0x3d97e2a8c8aa912d6306249bf0ba0ff318c9426d15f423a01b58fe43aae5ecb41405af606ea19a4805a93f807d8290cd3659d40decc4247d0cb00ff5d24d78f8caa8862bc74cb6b053197)
(br 82
(k 8 11 0x1641459031c47d20d9c1574010d3830534d8d9c0083fc6719c060e5c64c325c133e25c65f4d351897338caa833f303fe24e5f7cd367835f0549019c9a10eaa213e542fa0a56174bd19c90e37e338c833922d632f43a83f4fa1ff1f72c03fae2be7d20c659cda0a091334d9634c4cd37500c3396126988619cb972f46fdeb2dac6d65998a200ef82ddf599315e927d6580fec09e275ab67d30531)
(k 7 9 0x2d4b862d62e58c2458ef4b52e160ba7f1fc828bf920be9231053ecbe9c48b9930ea120c96de8c718e48e531090c4b614b92e5d20a062320a388640331bfc919c3940dd64492748cb35e53109d37b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1206 : ClosedState 0 238 (0x1000004c000000000000000000000000000, 0x5fff90000000000000000000000000000) :=
(br 88
(br 152
(br 98
(k 6 7 0x1c0407851c407dadc24d2e28ffd7443a351c1b498028d27490963d6178c1dc7946b138f5492396ec5710741)
(k 8 11 0x4beb1a849eb711b808cf33d24e44524d2c5db71bf8424cce29bc688ff1c71b523882d44388ba931a3555c2edc7124e2878e3248089271045e39920974de34e511a933224a087391a9332b6411f22c8d495d0f07d8b5712ec49388e24927a90f24c38ea8e352388e21ea333c6498027200417d61e854308e2a49d24e46d1249c3c499f8028d277141170921e6ab8871070e20e38f1f2a5871070e20fca1f8b771071ffa181e715d16a249178ce4229383f278909d243cbb70bb48d1fb381f6a468a451f502e4f9648e8278dd5e37199cb))
(br 137
(k 8 13 0x61452385d30a291c4b2e91be6936e05d8c8e65f5c280204903efcf1ce6024e62804bb963c833f180927143d31403c6c2166b4d6ba76174f4731d8928df3e3177112cba173142e2349e87ac8d03ed3e208bb183e334ee151ae211f24e62e9801f68f97693e2c6a49b8cdf3758ee41631760d1bc2861cd33808ce9b5971004f2612ca28011f1dbbeb26288af72cbb8edeb01d34905)
(br 155
(br 97
(k 7 11 0x5d218dc435bb143c37002867207a340f0de371c024e0fb6585087fd0c9550878b80114d2f1c779514cef0e12c9f205a99de8414a7008e379802860e317cc0143e547f96c46d3817e3010fc81f91c603a2a107d80ea519f23fda981acf00d68b48da14b3b)
(k 7 15 0x2cc71d8713bd1459163910c629322fe61ca1f2a3fc990722d320fb2547614e9d33e605f1c76821f900a3b614b2705ccb0f1041474044683883c9fb4077ccb1d86101133e71a4e3e639c4b96d4a97342209aaee4e16b607b0461530f57c1b83c05cbb4e1e39df0dc1fa24f1a097bf9e010998da911b5a2d4b271f87))
(br 149
(k 7 11 0xb076951b12b124da542d2f4ceb00f07ebad0c1f602c76df902fac6c39a56249536b88b9953546393e6e5cc2d2d6c6d2cb340b6702c05828270b75eb0160a12c2dd71e6c729dc2e5447389da889f12c850512f3cea2fd26fae240f26c0a7517e80a36ba8bec36b9803f49dd66fac2c4f9647f60ef8c3c5d38d866ccee20225a640f4787)
(k 8 12 0x5b0816be014dc2e234270f7105b0ad85fdf2348a4f0e2f8e416c9c76e2c23898c5c04004b5145f3acc61f422ecc276ae879363b017104f360fc4e1f4216a208b0e0e333c64113d0d6e9c0516d049f2c90eebc67294250e9a1c1c5085ada18d88a21c492695334431b9d66c9c2c7283f24e1d838864cf9adb88080a62cc8530b38a08c6029d42c3721dd5143733404b2e3c6285d4a105004b2e286a2235bc934a8eae2b2139ac38d59b59ab64de9a1cdc0768a4e5a0cd17ea7e649e24750b254073b71014b79)))))
(br 103
(br 137
(k 6 10 0xc519a1a59334dc29af0501ff32eb98c6833351be6608a6bddc822e1427a521bf8625896b26e54145dd8c8f83220e20ed6950a1eb77c1cb1ac71d91c63471cd3b)
(k 8 14 0xcd0b7912642e70c88eeec5bc88ed2c068b88276b20e4a06b341666965c448d29227e0b8ed227a360edcc369ea09220b165c41c95ac3aa47040b358e2651d411c4160586835dd87e1ee3221ae44ea3b657706ec6471654a2ca6d043a16008020286cd81a374b1043f291ddd80a3b5971075100d294ad7853967516489389e9dc7895097237a0d070ec25dea56444a87817361aefa6508ec02d2c34e54301512e5017a4370b94676465419c1f5ecb951db9836c8b58eddc19c1e8d7105f3406c1e443386817c31b756d0b415b))
(br 100
(br 113
(k 7 10 0xe592043b0283aa8f825070e8e67e7a520fd443b805d56c3f0e94b680e9f8086d3515e3a7eb209476364c0fdcd6c2ca8a3c0db98b20a6194e1b739f5baf2ec1f87a882fb03cfd4e015b9123c0f004791b6d5b752943f87f90757c81fa21f5b270b)
(br 98
(k 6 11 0xa52cb691a6534d24495906f12650dd2555ac0d41dae4c6d6685500ef87cbd31c0407d8bf6abf50fe5303e29dc3fba69203c4ad6003d69224d243fba71218a0ea25504a920fd3653d)
(k 8 13 0x49328b62d8b8671441d6e445b270b12627653342c650020e006456c01270b6d34c05f79ba21646938af13859ac2bc2e4c4fa63613a449102c9f34046b09f4d540f468028d07d96f224b126e24f344a3581a2593892382de68a25b0d03496bc5b4993859069f01fc9ea4e3caf5b051ada65b170f4b69327493902d7a13616b616cb216f228b2b6816cbf61ed90360fe586ce0f5b6d0b0d75)))
(br 97
(br 98
(k 7 12 0x3581c8f20a3f9493d23c6544c88b424b582e0212892971a092974a5b2a896e313d0e4f17943383c4348a4ca88da111e07f52f1d25acab09ecb0e3154c1fed2c0286029e4731e91493d1fc8551f284f4a41c550a34a6caae0892591269407fc6e92ab2a0361e27c3b298ed90bfc5ed6a26bc63fa95ec7adab01cab5b478df536399f56961fd493d77)
(k 7 12 0x328b913a180fb02a5803f4b7491fcdf81e5ba4858051b222a85c266dd2c49559177890a417024a185d7ad895b989072245b49772b9c84d9381f7a87910b2570961e5977bd43b281ebbb286707e38580e77890d75))
(k 8 11 0x1462c4d9f8508d83427c88366cfd455c0f0fe6c3986c7de81946d36db221f802b2bbb6868069fcd89e618db6853bbb2a443ef56c17488252aa44d4dc06a89ad0e034935e068af5949050b2e653cb8f391cc5543bb8508faaa4c07f525427a0e7647a443d23c2c35d4070ee3b94d220e02d62441c94244a6161361f22da7e06b35dc06894fc094fe443d9a0ea2399ac011dd64f45d4c8c7c3770dc4a49071f557129)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1221 : ClosedState 0 238 (0x200004c000000000000000000000000000, 0x105fff90000000000000000000000000000) :=
(br 132
(br 94
(k 7 10 0x79044061a18806f37604de46f17c0cc411013a94d96b18d99b030d3d05fa05fa0a63032dc9b036f06f3fd80a3a06625f814416379590143c9ec5fa2885fa0a078d58c1c312383a189a8bf5cc77016f6b35083816477303dd21d116f2b)
(k 8 11 0x1bc7604ce6de05ab6de0f457165b511101a5f77116962d2fa88512b0b2da04d2d9c3476f42c15dea1c05845444da1ddc9b4388b786800dddbdec55839bc741dc7a0aa220c2cd5db8adddbc44c74c1c40198d45b406442c818361169b798813019e85917f86c2c3d0587869cf80601673dab0070ba500d640b0143b032f02d2cf76404dbc4451630180f4b1ccdeb6019bd642db4344f87b7e2607689833d0319c8b0f46db40411058220b6d597941))
(br 140
(br 100
(k 7 12 0x1b46d070049c03b688b4c45b69161601db418c1d4c2d45a74a328a4166d138bd0feb641681996af4c388c41e1fd0b40fb20c47f24da5d5896010c437a20c7dc131b0feb6889e87107178310787f4d3ab3d0c30f46b88130703f51a4e16099943b8fe4143bf7b78ee318f21332b0c6c0fc9d27f96713ac37731a7858380171329aa6a93ac367070b576d5b)
(br 94
(k 7 10 0x2dcb40c0208b7831284fdb26d0713f36968c2030f9b113d01c31389fb4c16b1831e3978191e1c2dcb58cb70b54414054eb7813b71d8b88dd803771455c8707192de189b2268707112b)
(k 8 12 0x1dc03e0a88ae098f58e02657d226cfcb5bc2e222f41c2b32c5807f43f1cdaae0261e9b36bbb781b7711a27b6bb898bad815f4c583287ad8bc8d12d9c1f177a50802f483ad88d1f84b076de98b1104c4d938ce9b2bc701f8e6d5b01a9617d994168dd09d2068049e5b367eaea21618e16a2258628712cb45c1faacf48707e7a63d20c4f4b544441b07e1e2d0c4d4be060ac443c53c14deca03f2cef10301a1ec6a21885b13f41c3179b78198c5ca1034308acfe1c44029680d670703035943d634b77d3)))
(br 160
(k 8 12 0x110daa7770daee22ca05816b68891bc8179582b7717de91a3f1d20eda22161c66cf20d11a4e07b6898c48d4416ddc225607e5a225b2774c52698432750c391bc9a6ca1fb4c1301b367e099956c19d2c4c35044078be99b2b0b0130b38b68c79b0b61c4313271dc5e5ca1d091a8ab86d5b047360f5c44c1c4227a36d3315107f92309b5123271364fa61b564466c9b4f44404c9e347aba41d72dab6f23b944068f24e4e8d9e8881e5e89e6f4cab338e2270f13aef77034791b0b6d5b6541)
(k 7 12 0x9636a0836a591adbc8089ea083604c6db46d1fcd8260fd2c340bf52cad9c25a6c343c2c18d581a313f0164e179fab49d1688b691a88f202696bb4d80fa10766cac2cab5081e4e088fc3ada46a20961a220c74d949b08f4c12c027b564cb47642c85805b445e40395d329655b64571e4020edb760ee23160ee220b6707a6c1cf40d3195c6d7923514143))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1228 : ClosedState 0 238 (0x4c000000000000000000000000000, 0x125fff90000000000000000000000000000) :=
(br 142
(br 100
(br 113
(k 8 13 0xa7e8d931d07f26461561dec80ef81e013508e142cd986f87807244eaf1100b9227233f3d0de1778f220e468fc94a4c305a0a2a839d88dc7130a40225c692888272531c4e260f24a0e76463e0989c81138f817f89cd49b32894fc3caf5904fb139f84e12b0c9f66a0fedb3be0204c8e15b41865bd516d760e27a2176c64b077783f07050fd4c5b03cfcbf62de8c889b66898271a04a7e0ab35e5288c7f2341d6c013f270b)
(br 98
(k 6 11 0xc79431a24f038f07e41c7911c22ba46078cdc911ae83c4f526060e2d910b36e0687c7b1926232c9541fef65366d22d68b42a8f86255d3110507c0380b686d2d453291c8d1125)
(br 143
(k 6 9 0x8dbc1f9e9b414531ac852cb68280a463688cb40c131b6446d1aa14bd942455e7e7ad311)
(br 138
(k 6 8 0x4310cabe65c95ec7272a8366c47088866889c0537976bf342c4c131384e2fb11a4e5789fac44058985d2302db49d14134725)
(k 8 11 0x3919b0109c7c47329a81af301411919b04494069781b22ca7e16e444e035367f5e1605813630fc44164e12868279b0ba16279a0684c9b33516b4c70980163252d2bc669ee48023f271114b2657b681e06e384c339692938582918271302d568d9319554550988d27252304ebd1f094ca6a2b9220e2cd785b69b805c3137220682e386d0513154bd130da02095aef516b48e5c8b7bd2f6508d13b3296f41bf1c1c4652b0c8bc705cd0357dc1e0e27a2916d0b85)))))
(br 103
(br 104
(k 7 14 0xbf0c6f070e85c9df0cbcaf2acbc749b0161fd67123d2da3882c3c1e541d2e20eee396947707577244c7101825ce96e0513c1e97d2e20e0ad3eb725863f48382b89942b3cc0aafb03779102cbdac4eb943a2672874bc35096e3d29d91c1142713f0bdac0be0684b9711d23)
(k 8 13 0xfd2f079536858cb1d83b882f8d9c41cba0b93e5ca11cba633b0bcc81b8106c2cbe840f3d663bb5ed084b12c97a594e51ca0fd21632850ae8785c009a85c5b0fef6339da627a843c5097e48b7de0a2d85b0b3887e4f302a78b742de00f0bf43f25655f52f463bba101a961f8ac3dc4509596c2c1dde44149923a0a00d5e0ed3c3a7a01f782996916f07b2b92ee01992c60587f420a0294256de5e4a942521e41a5918caf1c6d9913b42713d3b0c44ae592aa1052b1d078f))
(br 97
(k 8 12 0x6209fa0e1e82994051b83d8cec0e988632ff24f4328cb927aee03cf43187ca839dc78789ec882518e7b220e98eee0be2074ee0a1b5e00f27259d0deba1692d79c8b22b2fc33bc5dc14c7222fc5577c95d05a4e4e9e929d88972531222737189aab827772181660d08934aa1cac052345d54f15d9888ae8166588e0b1ffa1816475d18a76270ec0f2750b19421693a282be347992759276b8c633cd788dd9c9173640e7635764633c83e591a0f27112523)
(k 8 12 0x56179f8ee2f230163fef05c1e5f0ee49e26f82c132ff879aa9d172f91863a10591c1f8bb8abae8261c52c5c6d2f0b4a107285c7ca319c4960bf1cc9921fccae816a12f2337c1a579c85daf6583f92460052d0baf17b69be648f9d81f0f468079ee485d967ee2224a014261e0c60a1a03959c80a3c80f632b073b0de8a014b40c5f11318f00c1615c3f2d0f6d0be22033100e066f87c44ec05fb0f3f3d01e0e2d0b3342e4b2643c7c01469323d01cfc3ddc03cfdac09f61e7eda078a10f3f0b577191))))
(br 139
(br 140
(k 7 11 0x274220e760354481bb844c5bc0adde24623185655113b1700701826c6aa4796dbc0b35a5bbc2816129bcc401d540e142f16e5e5a508441cec4b00e16128c7074b1f1116e5e044940e3eaae25207c11d3cf1ac170a35a94b61bcd1d3899334c3eaa6e0885e6b033101fd5c84ede5e03fbee4996dbc2c05ad83b2f551f7141)
(br 132
(k 7 9 0xcb311d98a1ef2c5ede1d851bc5e97b2e1415d795e2637e59c82b0706a4b2b73129d948aa01f24a761bd2444978ec95c45d0bd896f8304f141c4bfbc2f8904a0f95f9d8198826491cd7424c1fe83136f0ec6f27253941)
(k 8 11 0x16dc462821e682aa05d5441033104089c5f6ed4b232b5d0964649a0823cf85046112905c760fe78161f09c7647e682e21499e461da0989282204e26b604e222696248e276938980a081327438afa61194e0108d2ca409a5a088ae857b2c763d8b889484e0bcc86317112e926439339e4e9646045c407089ae4c71499d9267117016965b4988a12c0f945cf1c68a26176fc17a9492327412539)))
(br 145
(br 100
(k 8 13 0x94dc128b9881188ae89349253b02cfb989f89305ad817a64988b38239a1887a766982c8d24142f1d82240dacb65ede12526764aca10c961a0896cc449888dfa65b4939034920143d2fcd851721ea4ebc143d428d4af892f311e4031259a96e624de42e80cf726fc0d6687a4b49051255693253b8f0c59a3f5299a315b03c3fbd05bc7392a40e253b492141952c1cef3419c0eec6f5b313d1a6163500b49c7329c8ec3d1ab4c893f319391)
(k 7 11 0x526449a13b15e462848de41dbc928882e9cdcab8de03a29165debc1477cb3100e25293b8f0933918968319d0d55c5c072b8723b112917e56019245c390b74312189ab783789194e43c47f20a55a841ced2dde4435c585b6f4584581e683633818ce97a6285bd6dde44311423d310597707eca8781b95698b356284a4fd9c6b628d63a01948d6359f922053d6fcd8f85))
(k 7 11 0x12c05a59c80bd744a3acb162a82e359d9287231358da0b5b2abc8aa1bcbd6c1bc0c4b7a0b6b654108e3611c6d372a3284582a0bcde8966c9b566329e82d040f03d95bc340fecfc6b4a93f565b93e0a7f360bc776e2f5149f0682fdf14d8182ecaa8de01828ec0ff77606329e9781a47cb318f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1243 : ClosedState 0 238 (0x140000c000000000000000000000000000, 0x1fffd0000000000000000000000000000) :=
(br 100
(br 152
(k 7 10 0x756d01b3d0ebac98468e44c45271f1b48d39757b116090508b45390483e1ca2c68980503edc1c1e96c4c88048db688b1a5487ba858e58b33ec00ef81e3e07ba85518d9862ee8a0a3577cda4298a8acf126f8ce01078f9d4772e9e514ec1e8789ef255214674531b72f)
(k 8 11 0x1e80302bac982445f71a5ff014c927eadc5fe327646c2c0dac605510160e6722db4244c0b00a125f220200ea226528c9052f00f130b2dc1f07fb6e0a5e0f22ba017d85b381f368b72f0feb3baa7c4c098585e3b854f04c764f364433e17a44260bec8ba9750be7c76ce02f23680bc1f3beb1010767a6d453524e345887962021744c790497a47dc0497814790489a2858097b04c4e910b0120a5e3c824791d3b1f49))
(br 85
(k 7 12 0x3f4c43c038063402a74560e1e0f12fd8036f1a5bae42b510f078b1231a0c41c3e1654288c4121e38c2a090f950f2257501e26a21d4c40509730c422b8e3495dded6c27b68488380b3924174bc9f665114dec910ea2fb0c69d3c92488081597a5856b7f10ac744c1e364c07e3fb45788f3ee22b3899b26731094ba12a284a512e89c687b01296971f4549bd)
(br 103
(k 7 10 0x79431e4ba4f9073b00f27db2cf707dd83ca8a65cb981897feec6d03cc6040f47076b0f37e6f16abc3c8ad1ee59615895d5ec01f2c5073d95829bd98849e4e916a9d7e468f8e53516bd952f10f252340da7cd43a0f475d2f)
(k 8 14 0x24809d50f00f09491f07907350f9791b2a1f80996bdc683c83bdbac98d9249d8840ec42928e108fcc44595a88782104307b924c42de6a10efa38f6108ec1de40ec1d16561f89a88083b454b826a21085e6f839d8c937c1cee7c3b01791f01d83a2cad443b0fe4c0f12909887693071d08399c0485e5d43a8bc8400e5ca87b0041dbca218895d64c2b1cc289583ae85d2f253b8d1d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1248 : ClosedState 0 238 (0x40000c040000000000000000000000000, 0x11fffd0000000000000000000000000000) :=
(br 100
(br 85
(k 7 11 0x5e2d64862e61e4bc07119cc4c1c96872e62317430ca2f2e3444c1720c4e04240e41c3946f183fb091308c6ab994eee7289171c6da22c6ba867892f2529cf1811867f903f46242fec4fd3287c1c469f22279643a8db383e17f83fa3983f43c00b392e097349205b451188041f593f05)
(br 95
(k 4 4 0x4b20e8be34910487a6d2575)
(br 83
(k 7 11 0x2f1389281138f809238d85e4e01fa4e3e23894fc3c0fc8e44091297c285edf239be4c82fb07e8f93ac8273f2477c254891cdf0537c48824bcfc7f64fb1226ad1bb05e27350bf7d24043d899e4010793e44bb0780493ec7f671dd8dad4b34f2575)
(k 7 11 0x3f29aacf4810270c13d10124683f445fbc391094f2ea3e1f98607408860ffc9664c307e8f93840969cebc398f9380144c7dd44e121d4f440899035e0bf71aea3e1242de307f999451f27257b07ef6164c973351d4910480a8925df27210149e1fc09e805791e50d221e414c32319e249405091f2f))))
(br 88
(br 140
(k 7 12 0x35142174e1240179351540cfc6038646d093fc46f19422b4e2e19c0a0246d3cb8f89b468be49b469aa897a028170105fa4bc6178bf206ee09fa5fb5e9aaa609894097578ddc38e649d4204812e317c367e8fb185fdbb4bf650de94c00d08fe2892375380a0225970f)
(br 152
(k 7 14 0xcb2d32c1c05fa0f964f901ece3705c0f06c5ea6d4790283b658978d27b5a9431e41f19675468fea81e9ca205e5c3ccb02fd0b83f521e4e54badaf1cc8a903c267508d2764b0c3f2f8f540143c9cea5a9ef2e2c511aa4e2a7572c761e861c71a3e03fc72e1e03f335207e6597c76a2eee29c1e0e4686a8bdfbc8f80303edddcb70bbc912cbc5b52f)
(k 7 9 0x144313d945bcb528a18f2099e5443c8f8621e3ca8b78623c838a7791f5a9450c543cddc17150150d240088615a71f124376af32e204d6263cc4c9279530d5131f288a8f25e23449011f5a944010f4309)))
(k 8 11 0x13a531dc5e4a29a183abbbd8283981d0c3c8f829d8b237c68f23f2a2a29c1c250f0435925b50ece60672d3b79151f971232a1283b43097304a3e038cb3b1f014a6f6b5092f8500fef02978860150c1c0f77970c50f2f11b4e5129c6f6b0f77911220483f53a1e5c9dd44cb38c912ff83f41c38c4c62188291a57a291bc64aee5789ce5234b72d0dee2c0b6e544890a2025907e893020e2887f4e0f8281e4907e81e1f89bd04ff71a5c3c3a41facfd05e918d2ff80f91970795150b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1256 : ClosedState 0 238 (0x40000c000000000000000000000000000, 0x11fffd0040000000000000000000000000) :=
(br 137
(br 108
(k 6 9 0x59075d0297835210012c9a90a34ec740e9082c909a932813f3d29104014f4fc2ec0c6de8818d1a8b2013f9323)
(br 100
(k 7 11 0x466c9d88d2c9784611894be440c149ec94e419c9fa4a02fb67251da933e3e1b85c4da2bdc9614109a93e7e3384a923e020520f923b17a4a5e07e4a5e4eb20a4c8520e270451b2c908463944fb9131a2e30ca5072391224851031a3e0e7608c0e0159c924a3e0f805673f010dfd91b0ded61473038941d2dd524a0ab2138f29113f5061ff20c2312a28462567f38d2f5d)
(k 7 10 0x38e9c7c59b52f35452394c52fc8e97ae80e149c872148382885052f8b12c1b8a6775907051dc17659181f399482ecb239902ce494828539642892215907446298d3b075d9709252124a4a208d9d740417948062f6240eba471a0060e5d2309e3e5d2f8591)))
(br 142
(br 108
(k 7 13 0x4e80bd213bb82440a5a2eea8385a0805048f83f8fe45a0ada234d47a468ba1e3e09626918d0b071043241fa0e067fe482d0bfa042c912044db4c901f920a810245904c041664f4fca4910eb260e15ae4ea00c88dabd4986e97fcf62c82267e03e2c824e46168564f8b05226ba108ea52de2c85a8b1b4a44c2945958212d14a2de41441108dd073b431d)
(br 100
(k 7 13 0x1278dd3f1649e2fb1fdff64aa50f43f252902fb374fc2e2c33efa4bf92c4f779dd02dfd0c0f727e858984fb7118150c0288d3e441c0c230da8629250a70f27c88230ff43c27eadb8988103f747cec4ffa94128ff4a4141d744304c7b27116d50b02ca41c94e407f6a9751d8fe318382928da579f8463f859b49c409bf43682c1fa811fd91c2303c2c636d05071309)
(k 7 12 0x79480c2903ae8861dfc4c50f01c88761a83ca414b543e4414e581fe949d88d35237c485015c617e40ff0ff58ca43e441d740f0d80fcb0cb0fa999e32180fcb5d014d482952c7320ffc4d50f4308a6af11e7e279aa66c1fe9e207fbdc7f6c61eba2612460ad0c29912444205ca84b3f2443ca4142911826a6052260e9604c8d0c24530144aee43398b)))
(br 152
(br 72
(br 100
(k 8 13 0x1d849741b38c4ce40083b17e8787fa2d4ed236eba02e746eb541fa992305fb1f4c83fca0c7c1fa76123682ce47f60ec1fa246dd740639a70ec915d018522dd4e5bae899d42ce53c3281891d51659576247f01eb791633c714f7790e4f2ffb0022ea29c8b223fd15e50c7a873d23cee85c581e7278c8a161d8427b87f47f927a398f3863e52788f1c5910cfb590b3ba0f93c714c4f73a9c6b211fe1feeea2bc9780bf775fdd20bed663b6322c27e87fbe38a3dd14f759790905)
(k 8 12 0x653b4583dc1fa5ff03d1a57163a4125f26163a8ec1daecb8ea918b0145d911d20a3b092f850ef16970ba7603e414bc718ad2f4e46ae82b5bae83f77050f91290290f773c98a0f3c98b221e50c62ee97da8284317c985f0a2341eee52063c58b6a48df885c50f090bc91074be1461978078bf70e44a41e51b7e3ca193e41d2f048f6c329cb03fd291e51a5e0911af107a5edc2fdd53b5d23))
(br 82
(k 6 9 0x3b4110c8cb50293105417f0ba460ffcba3c83f33bc8b82a0c4854bc8f83c828f3c646ae91da846aeaa4ec031e5748c7aaec487e27164f56483e58a626f8a445677905412f)
(k 8 11 0x3b9d25f7a07c3c0f8d00f99091762403f5a24cea8f97de899091aa2d1f2f3b04e9eea6643c5f164601247320488b1d4b25a722a4e403f47c1425edfc32ae85a0a1ec5c7b2d3989017d82cc8ce7507c8827b3a28f56d0ed9f8c2cb382bc87601f5332733f828483e07d83ecf1a5e8203b0985733b8428785d0f1f9102c3b1f092f0242643c247c3543e452e1323e9d0f095d236b)))
(br 157
(k 8 13 0x7c241f9505812070a1838784899c307e407c8a5c1d74ed16462391610c7f7321203f205390165c098150c7607e51699a9094912e2a03ae8131dcc84bc8278385b1216039189b091ba89c71d8b7df3a87f0c3f2239860b162e8763e9e5f22821743b124a41e5c493d9743b0a446261e1214a74235d01e3f2903c2c1c25524a424839d8fc8b580390415249703e922a5d8d00a430720a5c108390454ba8e05e3b070ec7c822a1bc5441235d791d)
(k 8 14 0xb239e47902978e4086b20e0a390dc0ebb2e02d141f05ac82fbf0be0c135d8502c46f111603f4bc2fb4119aa151c3c24079881e04e15cc5d23136b24901662490f2f0907c230526a8508c2d6613fc7cbc1742ca49b18c28387c880a8d1651c2f3105e8eba2ca34590505686003e7dc3fa3f0b311651c141c8d2380582838452c82a09897c582605af52420a491aba8e01652210710c0b054131151d03)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1268 : ClosedState 0 238 (0x1000000c080000000000000000000000000, 0x5fffd0000000000000000000000000000) :=
(br 98
(k 8 13 0x63b34090f129547c7a0e03c4a1453b2215f2ada3c1e5412c86a217f281515d0bf96ea8828384307e8f42af2c1d023e07d0ad9188edd03456012a82a2410aa827c839ec782183f2a3c81775b1d00f1f090753a2058e1e3ee6233348f6ff801cd11e5615a88793e43731c04b3ee0ed60597700a5d07e9183ca823076b23c2ab08251faa89014688291954b5092d407e8240f0547dde38382fdcf98e81bb2b6d566b63e638241b55184090723d911)
(br 133
(k 6 10 0xce15aeeb6b211e30db56c6c0282162894809512ac592046db56c8cbb068041592aeed412cac021ace0847c3c8ad2c830112b6ac8163f0140d6704b687209d91b11)
(br 105
(k 7 10 0x3f8fad9dc0ac863a795b0702ace84b981e59076b0aa0907e3ab15d072916a3a6104a245112838171f398790740b680f2ab6461847fe8f578020f06f681a44aeb38536d6c9cc240f0681adb6a3845d2bb11741566c344bc36e1fc149d5d04c197601790711)
(br 140
(k 7 10 0x1621ea2462c47c444d93e9bbb512ed542a87ad6460947c4665840082e4a220f48c2511558904a6aaece84d87adc0aa34a029bb512a82bc838d5037848c5091902890779044ee50918b8ee41a55b)
(br 154
(k 7 11 0x2d9bad7320e83a6b555d0556116be6b73228955748c1d288e4558908d5eb6ee2a8ca61448e8730b11ada08120aa1f9612e8557309d50725de8903ba157c41a17fda3775e3e1cabda21295777666437664dd57e18f84aee1023fbae6b659b45020ddda3e9f086cdb2b5df8911)
(k 7 13 0x154a52a2ede4592b3655453b3885361a22005446e2c974a2aa0844797e43c6f2c40ff9f9be127cba01390d1759403fc75625a81d27ca59751ee6233b83ab1112b034f73704565e45b1488f079501f55bb238aa6e0373e4220c7d9c519b0d01a3e0b5911af05))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1274 : ClosedState 0 238 (0x1000000c000000000000000000000000000, 0x5fffd0080000000000000000000000000) :=
(br 100
(br 157
(k 8 13 0x27148741277c9c13dda7c9bd93f1103ac70423a05c862744fc2a81c8c12908e9ac98bb0f04fbd1139f8d117488c3bb249395a1b75351223a8fec9f6d90124e054885d277db4109d45f2172751d27c9cc93c71d9a830d5918a413a483fb2481ccd90cf97ecd503c9fbddd9110221dab3bdf0c322b9139f9e9be0e80a0e522471c7a1e8b2552fdcf84e55e3dd82e8349013be588e48917c7d9111d44e4c987122e46224055d954120e221d00a0e46089563a7a763e0fd862e2dc88da0946d37b2ea00f074a2da9413a28b270b)
(br 137
(k 6 10 0x103265c8ecf44e00a8917cd0959c7714a482e2347892171b829becd06e1a92c33e3e528f252108b82e05b907cecab108fc9d641f678cf1f813150645bd1062223278d)
(br 152
(k 7 11 0x7816b211c681e11c6f6a44590464eae1384cf5d48e8a8b2722fcee0b5938c5aaecfcd50ba90f0163f1ab62e0463e1e8d14e891f593b1ef7629dbc867bddac81649ec87083bbe4bb4fcad45b1cf1b68d83293dd96e2d8bd38bf27610f75)
(br 132
(k 5 8 0x309e405cf9d4058d8e130e0ee4fc3c34611b5141da2a7c7c03fea7af13cf85876278d49)
(k 8 12 0xd6d164fc0ecf6a461bb048df0d591f1844e1701cfe0a1604ba80bc89241b8e3085f0c497324c372c83c2d943c85c463e0ca2eb2035ddd5b4590683a92174e03427593f194d48105f7c05f0c8c9c7c05139e61b83d945c2c170de176d0d3cba8dad85d308dc1a328eeec26cfc342e7c8a0d8e36c8d86ba80b17f99b4e13e1a3e3a858d8769b66816ca4e24574c220f34ca2e0498483050d3f0f0540b148282e3b07c16419f828681777148433e0b655951)))))
(br 88
(br 142
(br 163
(k 7 11 0x2705cc78616c9d960496c5fcc0093cd8ec154a83fb93acd8d6761a0742e152e82e13e65a81f69f025d66c5b049d9582a61174c33aa50b7c679ae85bf36117132c257b10ba0e5b3b910ae157522d3b6e3ab2c74293b187c60078d6cbb1ce0fda7151725)
(k 7 12 0x751b2ec6e0d9f05d808b812ea366585c0b929fed65b40084a1dec84a7eea360d835420371c5f606c07cc15407cc2e839deccf8053cc4b967eb23fb00279005567c009d76402b52ea4a7e360282e1f8a415e43b2ec5c9567dc1d8573e02096ec092a4946c020246c35d40593a7c765581fa3f05599b0c22bb5058760bbb05c2e8faaa2922171d8ac1eb0f98b63b0501cd))
(br 102
(br 135
(k 7 11 0xc2b70acc23a4682fb3f7903c17776280bef8faf405f7f9c6737c3fb59e4f1a4a11a4e2f90ab8d274a9b77c6d3505fb27369f815cc93adc3a46bc8eca103f3aa06926b49f46cc8b8fd38df1d88a4e3e3682e793f751b)
(k 8 13 0x4af50e8ec8d1f94216f21b8173cb387617cd010f3271d80a48cbad08a9224a59386e495505c67cb018d2640bccf1846ccbc91a671251bc62faa1d807e858771af20e05ad5273abc8928d1715a71f1244a158942b12dbce84a3a12924c21bf486092b3b01f9d50ec4bc609094543b12456248df98ce17ef8c96742470c3a2671d866593e674c72470d43bbe66a9d8bb152edcece1f892028de3251f170f0daea03c1fa161b401ab670773e1d80a483b010f1f07917de19cc338b9296e1d9b3f0d))
(br 137
(k 6 9 0xda6cce7e1fac868767085c04499a82e7eb21248b7a0099f2e3574cb38d22112eb08bd14b0962468baecc996314148d62ae9d8385dbd891f)
(k 8 13 0xeac23cc48543b708122cf0bc838595d09b3f590d27c92768342c761e02e270f3f02a2e271d8f82c3c84ba888d80bc881f9495718412d60485444090ad22c33a04754128902e222a3e6a8f4120f5841215110e8683d610ec2e1a22c1f603d360fb6b08c8ae8910247fa7608f4e1d8682824adc238434e1a77907010348db502e4e0d1e48d17b5043cb3abc8ec1d5c5b874761e074761f6ac203ed223cba8572701f52222e2a22c9ccb1d3851646c883b976e3b5d25))))
(br 94
(br 92
(br 79
(k 8 11 0x61ae435ac855af0ef0c55536105c553b09d520cb12b02a44f3028b883051060a2b3d53addf317090ebe663a998e913a958dd21005241e0ac206ebc490501a3601128b9d4e6640c72fdee959d8c7408c7496b3b09024c75918e57621260c567663b85e4140127cea2482ac8d56e9d9d4dd052b0ed2ce41c0501f74092c83f437f8f58e3f8112275790c70db93ac198e834a976a925179915)
(k 7 9 0x1e1fd3d024016168b6ba92a0046175996d1541a1b46dd417edfc0e027bbe39807779313ac7076b02a2e750eafe579d6667566da02e1e4f80e4abc2d4e6642561753d3f03d390ea3613aa20ee47a1f86e0454049840aa20a82403f46c160dfc1741be12bb1015e4092e8021fac83c920b0607e1a490539070b))
(br 137
(k 6 10 0x2e9e9ac334f4d621351acbb4f9e9f8086b491084183829742a7eb20ec68c33082ebb327708d35a04ec8dcb5d1cece6390876834905071f)
(k 8 12 0x1f753c82a762c9d4e4548ec3f75150762a1242124958283808e847352047c530b03cb24a2e55c5887c3c41828e5259a50b1cfc1c05ac1322a3e3d0f668755724455b44c99a7a2a3a0d416aed60586e829e85907ea64c7051f21164ba0d12a44092e958785d0f00e683812390592b12834e5dc4c9dca691050e5741c9104dce87c894c2c7186d6aeadaae1d40a3a9860332813d00566da2c903764f80976ea3e1d43c9b590b153f51)))
(br 106
(br 92
(k 8 12 0x13a1fd3d6cba86a809384e8d9503c027bbe13a5ad52718e0ed60ff2ea27166bcf4fc01024091ffc783b16b08ab1e234027613aa03cfc5c89c3efd1a1bf5e275d049dfaf610ac96733e048f406642723e7cd11f849c7010513a562ac79a20a392341ca480849d838f83d04b763c2e426055c0241fb2a27cbf8cd4d9f96461479e83613aa10227c95f8986c7d109f202848b209d583070b)
(k 6 10 0x1161e9cc3d05d31f4404d423f1e7c23d271c047dac1cec0b07e3a0b079311f2a07ea613e4a60ea2034fd26098f0b01e01049a20e6a5c9f8d5b90b6b57))
(k 7 13 0x498680d0112ac8118309402a247844346c2b8dec8070457f74e0b20ae115eecbb4fc8380d0b53af2afc62d844111fd848db684a2880811835900fd1b15c1b113f0d9b0345926c01830d116707e1b3540f4eb60a856255b110942b22c946a92d4ce84a129fec0941fa4fa212d0bf81bd117570f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1292 : ClosedState 0 238 (0x40000000c010000000000000000000000000, 0x105fffd0000000000000000000000000000) :=
(br 85
(br 77
(k 6 9 0x1b47e5a14f445aa5d91df167a813ba5b5e0f83fca0cfcb40504d2bf89e27817742d571ba7fd145a941fa3762d4b628f07)
(br 63
(k 7 12 0x8d0a9138d0a9138d2ff8bec04e3604189645f60a5d812271fee36811132d966369cd906e02a3c4fdcb2da0244f346c0f4f72ff898d8267ba6c14c42e825028f308d80a628a1754fba81478bbcd0e66d841b3e0bbe6539c89c68c2374ff616cd83dddf705593f)
(br 56
(k 7 11 0xb20e1b0081e8bfc3fa07e8784a911fc1501c08816ac996d4a0e271a00105a5070271e7b9a619aa0e0085fe7a230728f03fa8f588283d2ec80083cf644150ff21d528452c98c58384f9128b20bf8989e8281fe80f542a0bfe0fd408381f9184ff21d0afddd8b3d133f)
(k 8 14 0x468bec8d07d380e5b0127c023f879f82ff03f40bfe04790a62f903f42ff13078d03c813541c6db422c683c468388cb74e36b64a909878d88f07012fdba9863fa956c0d0a7aa07c9fcaeb11300d8cf20e6a875864085aae3d3f1730c7e22de447817c5164da78183c8ee91a027543c09c684081c4e345fe2fb01fa079226e14a0f229e6c9fc36a795d1e0e26aff01327abfc1c3553db51b02d917ffb89f00e5dc0b6b67dc3f8487898090f1ab02099e41db5b2ea3614d5c07ebf80fd368381fc4c442446a5d901d1))))
(br 79
(br 88
(k 6 10 0x162a51d4240bae825170999187ba618e8a84cbce3899172507ef617ed4c99273689ad86ebca9645e6c3128b152e89624e028248d03dd13014dd3d5ba86ba087620a81093b07)
(k 8 11 0x528396613da84f76da0a87ecd05798156f23cb65a3aab4053f1384c182d0507e7abb14c5ab6de23402b6469380a739c9f84898392d16d0c390900ab62daa454e706ed4e45c95ec0e5bc4a1c84ea8de0912877392d5b1922d0507e0a39250147213321c8725a018c7f5051c8ed0c3b0eec4241c44133862a4c82a7f920a0ab787f611c859c31f8a928b93f106fe1db18dff86121d8ca3b17ed4c554ce180fd6ed2802e72344fcd17c99a2a97ee7ccdbbc70729))
(br 83
(k 8 13 0xb90fedb2020989ca70bfc471b3149c3c15f613ec5f78a4eb204527da4c4f44c39104fb1361dc98661dd93809a804fb13d15c89c6c043fd80b72376f5bf5e0b6649d642293ec19fa4fb9939e04ef205147bba2e9120cca026044ee40256a15d1991e827024e1e7e5ea045dcc83a23dd170e4091730c148113b93dc7e01918509456c2898f777008ee1fd00425f7d12ee153c8f0481a1c92bb82be184948d15fd926bbf7010de255b07f6bb09851b04ab6049485327d977a2df010f75)
(br 81
(k 7 10 0x2ac4206bc4089083b9fab11e6111d901df2ecb20bfc3cc9366e4ab3b013509e01f71dc03b20a43fad90f1dc5220d36139f0121750039a21851930214813bd06bdc28123d8a4149b6105ffbb0685aab2799590059947e482ff80a1757ebdee82fd9693808997b0812fd88c88f772094260214efaf50392264ff209f784c969fe5ec1323270f3f)
(k 8 13 0x57803a27e424090268ecba91e39029fc983f070ae356e41cfe4c6e903927e6a08f1a6aa9404fc346941e17648c813440132623a2ea344446f1cd6c2ec856c6c99a95e264ffa20138e27abb20c4270259027ee9b0105c2ef988e72271b260c713d9d15785ff0c4010bfc4c9f63f95f1ee484af15ee6f4fdec3b23c0fb26cde803d1c1301d13f1a908b600a7e4b327f0d4053f07931d11a579fbd91a3f23004c6e880126514945900e39fbd9764f813098dd10077cc73440226253f112127)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1301 : ClosedState 0 238 (0x40000000c000000000000000000000000000, 0x105fffd0010000000000000000000000000) :=
(br 103
(br 104
(k 7 15 0x96432ea3d733e3b80e3a47a641cf481e52027e86cd8c5aec40598a54741f246ec783a036e83dc8283901412a60f900e725dc1c399905004a613e6078744460878755eb94303f5d8ac1c74074c83b5e3a4ee0f922fd304bd23e887ae8a90916e1feae9627905325ba060e6cb455f8296260be496478eba8b70f30a3c051361e4b03071766a309ac3ca94bc191)
(br 92
(k 7 12 0x2fc1d742edf90c145d2501506126080a03071d20eba60afc86292504c2d47c16278e3a41c95b21296219963b5d10c52378ba0363d59110c524a00d23ec82f444c6341e58071f3b090f16c6cccae871885dd6d824a177323e3a6676499b9091730440ccae80a6f8f1d)
(k 8 12 0xa40e35ad84f5b32c1c0f6bc1012767b014745d355dec6008348606b2828b6deee06f917c92a6a5887bd821cc8f40f096b3b06f2b03fccb1ddf93e4752ec560a3b431d078f197821d704dfa6094876c12643b65838ea193277608b84f814060e5b17e803fc9f2435b014060e965d9846bc118d6c5c072d85d992d8066aae8141c042ecc9f85d4f1d20fa263a0665ac3e44748bf40986d745c04d8d743b4305c58839acef8c3c29ad8069e627ba06c101f7676b1074b0923)))
(br 94
(br 108
(br 67
(k 8 12 0xf10785dec11c4f455e12ba8e801789ba6a6e8bbdc9847590268e810f37c0f27d80b68015d97fd8e789d403be03cbf7023e13e260212ba81b2867c04137505003cbf63fb06d073e0a020780a26ea05c1437e82e79054ff812057f04fb03cbfe0a079d496a6ee645dba82fdba87c09e95e3fae459af07e9721ec3cbf63c4c402ff114997ffc5162793020ff43920785ee55c050b9945087c88ea17251bd2205fc4b20a5d310fe07931fdb4170ebd82d7f0bfe0e3da113dd0b)
(k 7 13 0xf6f85f27a1231b2a009e80a4248b69a82c9083d920a2c8f4941fd8b5133ad4864bf878284982463f8611a0f810b0ec4697fd2c810f2e5322e3e221e2bb008fe68993d2647c843789f226a2047c130b4b8d04f029d89e05dd3d0f0715436928da0b321db34dd213d1d))
(br 140
(k 7 12 0x2e9188b1ac58b74f4fc8c3c1627e7a460fcf43e22c3320b445fc1ac585d07f8f0c2842c99350f6b23c113c1e237c4c10acec3d740ba46761e0a18edd2fff891a96350fc7a09faba461749fa561e060e11b2a6d0b907e9185e18230b07071e381d83761e1581e4616d61c61ed605fb0fe36d057aa3c83802bb1627fa10fe30b3f57)
(br 104
(k 6 10 0xf090dbe20f0500f90902a98de05770e4de03c1c1441ac43c244403c14078281838530b5760a589faf04dabcffc42c0b8d02c3f05e887898b2b57bb351a1826ad63f0fcb5d)
(br 96
(k 6 12 0x2b13658393e52cee3aae54c174c8050772a652c00fe33f67eb045d9675772501e0a3a85f9409b18946312cca5826b93aa98480b350783513c912c1e35cb1ac0b1ae188ae33f175d)
(k 8 12 0x3c8ecc20ed741c6dc10c1c9324b10b8ed8c4bc604ec4761f8bf9cc9823b5303c0fcb027ffcc3c1cec6308a26738df98bae848fe076641d43cf4a95b8ebfb087e4b0ea7e5a4c8b9c817d50c91f2ff84a3b3231c2c1c9fa37c43b0f075d04236cd4692c3a9e83f8dbab68837f0b2d07e7a36b351baa0fcf45d97fc7e645c3fd9aa073fe887a3cc5f540e7ff105c3a9e87ea66463275ed627f830f0911)))))
(br 106
(br 96
(k 7 10 0x3f27608abc36c809c68be42ee19f9391982244ba7e472609cd4df13c6ca80481f25a27e335b2026081c3cd5ac0071f351a45b54fc17c8d5d3b232424279500a15ba89c1e2c3f2c8249123d50f0b)
(k 8 13 0x182186640fe182ed527c10c6051301fce17e95996304ae678cc14ca5807b191be626ba11a4e3f990eb263b0743092302983baa364c771ac3a0e771e1fc6c85c1e47aa0fcf43e5ac2378b704ef07e1f9923087d20f075d1d3e2028e8861e5da4c3081ec62780415d4f4b63c13c68cb6b6c95e7a1325a264e7e2641415cc8b80f073b0051a263e3c7a4cd1704ccbf14187858488807ba89d5e7e1f824139fcc91b0403f54e9071113cc382162444e6a23c3a41c4417244e60c885b581e8d958b))
(br 88
(k 8 11 0x10c9b18f1843c18b0864e8ef8d5c258dbc73205cfc4407e45ddd6c431e40b8b796a78f0494634c878a1a940c1c272d5aa7e075700f6d27c807aa8b03c5d6c27b6b645689d3ca7018d15d8a1f83220fc4c218de96271a1ce9b2b10c96264e10e6c0de30102e4a133f0f01e0fd00ca92be08222eda1387623b25280c4c888b9f8d84896068c5bcf1258128b0f250197a3a6ce0836098c7dc271524a31099f8794f1a2e037ee7e08ec88aa78d7915)
(k 8 11 0x4981eb71e498313f04af71a1bc4af61eb62a2341f1e1f8a95e3d07e0fa70967e0f052783de82b8d13db7062c8f02825164b2345c04c680ad49fe5160396c2a7f833f2d1171e151d0fcc18b009133f150265fb01c5fe09b682d3fc85b068b3f5b0f11013b205d7f605c27dc5b4f6d00f2612ad826131a48894563f82a2bc10b848fe175b0f0b438cff65aaff13a1e1704fb450cff7f4ef196d09760a826a472798b3f57)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1314 : ClosedState 0 238 (0xc000000000000000000000000000, 0x4105fffd0000000000000000000000000000) :=
(br 133
(br 132
(br 100
(k 8 12 0x24c6f01a0c249f07b081300d3c1ec32207a93034f29d84c43d0064c048d89e048d8fec1b5687a0337b256804419c80c54c1b78db686f1067a033e4216c0183259c8240bf5067a418481b3806018d8da4d95213b2021e1a0ee1331cdaa4f41b786dc8500afd1b06234b40dbddf9cad81bb7058f74f0ddf8041300c6c98f1032343bbf8309250961edf83fb010040183004f7bf132dd7e4ada3607fb3d49ec83d498084c867c2fcf4120602efd3e264faac16d4b687a09d9016779)
(k 7 11 0x1ec3d96b78f16f25bb80795988cef24180f1b03cfcc40f0d0233a18836dc72068260cb5bc49c683c16c3c5fe6203d2c35dc2c3d98896f21d894de4b0d1264a6c9667e623dbc80e2516d52de0fd9d26961a163a0f20e5e0242d5cbb048189fbd8f30626cfc34610f3d1113c41989e41c797b01d3f9b0d93b1))
(br 140
(br 102
(k 8 10 0x2585ddc27a2c0f6f0bdc80187e280f0d4b002a70f17770b1e479bf02e7e05d9db4340fc4db6d4132f2961767315e2018ec13794b09fe1fec9f4e2f1a3e09f8a0615f5403771707cec3c8c3c85d2c4b13f217dbdd5fe7fb0260139224310799ddc5c3f25d8da70c6899ee0b938793e03a2044463e559e8266707b6f880ff0f42b523792c5f83929c8ce2e4f8da8d9302e4fd0b034f41)
(k 8 11 0x46070f8261e87e4618b08c7a9e8208d13b5304761e46118f504608960f0b7705fa46f88561e52314ec07e2819184f392147a06820e4a0681be25893631290f01e3e11da8b84f3d4988cd17884a0823070f83e5a19c7c5c1589a6c3c9322c9e7a07e5161282020061e522eed4230f1716ec2031c82e12824a16a3e2e770ee0e9d0b03f3d6c8683f3db5b10060e46015fc0fc87fe058900c1c7f09414b11))
(br 134
(k 7 13 0x1e48e7797a25bc1bddc2c3a05cf216016064e3080d4f30a58b2612791c0c5f6558840b1368359776da703c476d1b6f0bc165709415b02c3a136593f0243c1ca41cbb82c3b9d89e593917eda5979071dc590785938c25b1d4125)
(k 8 11 0x2d2c570fec244d04234247a59410590b25bb8ee2c8a94807c9e4ae1205c98520b214d5776d594107250068b8a82a4692bb858010901306f200ba78d02e36dade0bedaa1226058458d7b01b5abb8b80e279c6b2ef7eda4a82b6094a5624b14e0960c1f92d385b78de0f45fa4a52b12d009b51306816166347c1a29c4c536a4a2e05cb212c4c2d14c1bcb780206e0de40dc081436b646ea44c240d93e027a16c98966f09433c4261ea792616c4c9668c9b68d8dab216c2c0b9316ca7591f8d254111))))
(br 139
(br 132
(k 8 13 0xac5b25bb8b62d9681372de658e82bcad280127092223eaa09d270f1107cec24378245af60262f97b0e82c1e4ec4005576427db1c2f3533c2ff189f88a1fb7893724e4203f45277b09cbef43944804dc906de26f61d8e8de0fe8de7e5f260552437916952ce5588e40bbee6f2ff8fc4cc64c6112826deb64884c242c0bc76aac2258736f5b3cc76aa921c85e179daa928113b091f41)
(br 140
(k 8 12 0x18256ee568048c2355182ee5a83c6280297d2171f235b1bc008380fb20b012963e465a8cff72a8047c5c44b70181e56178ba3c9ba060e161322e127481d32963e220d57401838244081d3867f15d1f552905707e878463e184120fd2e87c048781888789862e461d888faad88162791806119392801838f8060778e3f8601804fc1d8f93978ba1762984c75e89cf181032355126270f978c30f3878e3e27231bc461f0b5b31c448ec7e044e2d84606610b1141)
(k 7 10 0xba2e22b104b15c91d8122d0945c04d9e012ff8f8ba1696225239a4c7604c2c07c24b2f60488ab2164a4e01f6f13081251f17099251f277b03e26768257b398f8b89c2d6c4b12d0c9305c0fd389adb793212c4e04242e8583f81164978e3e3b02c2cd38f8b85b1f27251141)))
(k 8 11 0xbc4a5d1d8b05eaa058f1df0597ada080994c585a04a4f977148125a962e84a1a2e22098ec2e4fded547b1b42d6c2cc421a3e6d0588a09c8411bc675d11390015573208520b4280444242b87861e0918f85e8203dbc092f13e3e61a843c8c1248c7c5730c8c3c05ac390581ab58513e3e1c88c2c2385030950f07e904091f01111779a4903f9a0fa4808b5cd85559101e122b8aebaaa12cae8b6b104575d55082de0083424175d113959b1)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0xc000000000000000000000000000, 0x1dfe10000000000000000000000000000) :=
(br 125
(br 136
(br 91
(br 144
branch196
(br 132
branch207
(br 138
branch216
branch221)))
(br 133
(br 94
branch236
branch244)
(br 98
(br 115
branch257
(br 103
branch260
branch265))
(br 105
branch281
(br 154
(br 157
branch288
branch296)
(br 77
(br 175
branch313
branch319)
(br 168
branch334
branch344)))))))
(br 130
(br 132
(br 144
branch356
(br 104
branch366
(br 129
branch373
(br 114
branch377
branch380))))
(br 144
(br 100
branch396
(br 88
branch405
branch411))
(br 108
branch426
(br 116
branch440
(br 104
branch446
branch456)))))
(br 142
(br 100
(br 144
branch473
(br 114
branch490
branch502))
(br 103
(br 104
branch519
branch526)
(br 94
(br 132
branch543
branch550)
(br 115
branch567
branch574))))
(br 133
(br 132
(br 94
branch591
branch609)
(br 138
branch627
branch641))
(br 115
(br 132
branch658
branch673)
(br 106
branch688
(br 103
(br 148
branch702
branch713)
(br 148
branch725
branch738))))))))
(br 116
(br 130
(br 129
branch753
(br 137
(br 114
branch772
branch777)
(br 141
branch791
(br 133
branch810
branch818))))
(br 129
(br 115
branch833
(br 133
branch844
(br 136
branch861
branch869)))
(br 131
(br 133
(br 144
branch878
branch889)
(br 97
branch898
branch911))
(br 136
branch925
(br 142
branch933
(br 94
branch943
branch954))))))
(br 115
(br 129
(br 140
(br 77
branch969
(br 97
branch978
(br 89
branch982
branch987)))
(br 132
branch1002
(br 136
(br 137
branch1009
branch1013)
(br 144
branch1026
(br 142
branch1037
branch1050)))))
(br 130
(br 137
branch1060
(br 133
branch1073
(br 141
branch1085
branch1093)))
(br 97
branch1104
(br 137
branch1109
(br 101
branch1116
branch1119)))))
(br 114
(br 130
(br 88
branch1134
(br 100
(br 133
branch1152
branch1155)
(br 96
branch1169
(br 104
branch1175
(br 84
branch1183
branch1188)))))
(br 136
branch1206
(br 133
branch1221
branch1228)))
(br 130
(br 132
branch1243
(br 102
branch1248
branch1256))
(br 136
(br 103
branch1268
branch1274)
(br 142
(br 100
branch1292
branch1301)
branch1314)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x11040804010000000000000000000000000, 0x20491118400000000000000000000000000) :=
(br 109
(k 6 8 0x1606a0e24590682a145f82624ec2cd082c0d0260c77120ee251cac3b0edccf53544f93b891ac0d337f19)
(br 141
(k 7 11 0x98c8852705819ad0646d6f2a034935a56ee99dd80a0ed35bc13199306c06dd92a376e0086f840ddbb78b7bf06f843307f82ac8922ca14779e074cc760a629af0662628c848f31d0cdfc198e9e6b77f27c8bff2a56e6fd1fc1ffaa1acd49d0eb6a14638e99f08bff1adfe2c7b9bd533a3c4def7837f2a422631d003be6f3b092b)
(br 125
(k 6 9 0x17603fc1de12b22c8bbb22c4c8ef083a0c82dfc1fe56620674cd20dfbaa07f83f1de145958696e47e8d222ba4af9ed066eccd6419bf8621909f200b1958e83349124c60c34fadac49333b09)
(br 117
(k 6 9 0x830d2c8560276f12b224cb36e2c9a868c8092b234d22b1a41e12930d00a5b8cb9986734a8d8422638474ad64ccbb13506122e8656446804059acff58e11d192b31)
(k 8 11 0x1891a312b3840ff384ad64cf3acacfa02b3d6407f8111d2b310900a03ff858a8331164bb315a9587d15b68897d1916a7d891f5acec35884ad76620afa446959671ccc4f4c0ef5516561a4d4272604f7cde1f0915a42b21a842da3b0bb049d83ecbbb7103760784c1906049d95c4e988a0f1a634df34ee809abf41317ce395976028ae9c1d1dabe407ff4ac883891d874699d3f826590f94e130b02f4fa424b31fdbe6a2c8331a0b1393330d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x11040004010000000000000000000000000, 0x491918400000000000000000000000000) :=
(br 114
(k 8 12 0x64c5490240c9887a92558575234193a8331a0cda8680bf5ad2712751d8fa8d33314bb0aaa9fd0ccea3a8b266aa25512320ca3442661a35817e829278b12470e1596b498c8122e8e60ab244c99098a3f43a8de8442470c97a1e92666be24f151c3d754925447e8ba1ff3d157124917ff8a5d027ebbca8eeda337611faba698cc8fd0559315061234cf40e62814744193e48327e8bd69ae80ee5c5f3899331d7)
(br 104
(k 7 12 0x18912ba1d7bc37d885097589830cc1995b9810f7b98621bec37df9ae86219ac95c4db88fd11fae610dc86b37d8628fd27f6260e7435c48cc509981becdc56d69341c4a7f4934680adae0e24c51fa1546fb0df707130afe23f43ead4cc62855d07f3327f48fd7311fb7256bff)
(br 144
(br 98
(k 5 8 0x8503e7b0e428f47590e56837f6b0c4ccdf6038cf92351ff129fd)
(br 170
(k 7 10 0x2117243de02c227a2bee484141bee1421428df63e86ba8bd8106c847d1f3189214d7249995e05baa1431a3fc1f92349fa665610b6642b5e7e046300deb47e8df64f91f214ea2351fe569fd897f04feb5e24ac47e8df615eb9984937d9561437d91fa23eb98942470589fd890ad17da7decef7321759d)
(k 7 11 0x109585621cad7fa35c6fb33630706fb6d0842b4fe99b9875429ae660a23f43337d8c82267c80533e96295bf81aef0c47518cef083247f8926bce8920b52c662892c60c51fad705031c537d8c83fc18c280447c433e6218c6a3f413e4c70a13e4e6426fb0448e06fb8110b1f28423fb20411399086fb1fafd72b1d)))
(br 174
(br 149
(k 6 10 0x12a212b0c86d2b0c856341927485d61c6b1ac7a3e5a83eb2661d45619818700ff099e96c1d2b2137d8560741feb2088645921064222135310331a1647484cd1fa199d4329fd)
(k 8 12 0x1f4cd0a165bdd40750642be27f5644fe80ff166dc6c64df60211d4f7504fece9fedc211db54686fb46837da2ca88a194fe801b523f49d2ffc3aea42b2059854f11fb1b2a17fe1d2fdadc851b210e73a4abfa7f51cac23f444158e8c8223dcad1c47f81b49f98f74ff8dfa576e0ac74fe0ff190d26fb43857ae8b2a0cf5c5904432568fd8d047eb9958efea0ea47e95cec180176e57aa354ae75cd7fe13fcc59050df6ba13e437df981fe323a8359f47e93e6fb2b1d2131))
(br 184
(k 8 12 0x19164df604433365ba0eecc4089a90712439d80f0aaa5a85d37dac80fb03fd8a19310645b67a0cdf643a155417ff778a5d2ecbbb719314f9511c2ea0d7c326fb0834f5f02fd055913d855427db84f2cdb8289f8a83074d55ffae989085de2988ba188ba668fd558d1643b19224ea3301d130a3b5516432bff4fe83b4fe82a3b870c4113b08403fcdf647e88dbae841c49063bddd12bfd2127c90e438592a4fea38f61d21c90844198a3f4831dc38882876044157fe1d83ec5ac383d9b5d83eb26fb2ec215947e99227ca24fe9fdb7190d)
(br 194
(br 34
(k 7 11 0x158043b77124230a0ad5f22efa8c85d771740e95adc292659158c847e8090ed77735cd75a9590ed75919459521c47e93e699d5dc330f020df692438890e323e1a3b83106828351fd90ab23a8df75e563a4215584ba8310e47ebf881372391fa3a571a0fe32751ae1476ee9fd)
(k 8 13 0x6286259050b23a24bf95837dbf8c87a576c8470c9ff4c54ffbf80ac55b019b762bf96ad71d459503a561f9dc020a3f8c88fd0ac330f024380a9221c1444199bec8fd191f0d0aac2833cc338a11fafe11f5c8fd1d2b8d0f6bff7a8320a867142fe964145b6c8cc47eac958e908761db988e199ac65fd3fa02854034140fc95975dfd4b72dc145927f45927f6dc657fe2349fd073b11fa37d90e160645fa21554192bb71af6e8b2a0f47c8fd05917e8236e0a0895c38682b8723f6340cca82cd69fd7fd5))
(br 54
(br 214
(k 7 11 0xd98c560d98c568b2a4fe90e1a06fbab0df656954f0df60ae061c351a0adfc15b6c4a7f4ec42db9bc1b079141bec42954f27f41b6e323ccc61bf5e663954f2e4e6422ca7f4368d41f61abc6dc34f33183f31a56bff)
(k 7 12 0x6f17e81f613fa8d47f9583391b3e4527d1ffe66313e1a1bc69141f656bff076de0d4341b91db63476068e71b3a57522e8b2315a958191b0657fe23f4ea759becac07fcf4b25b175543fe88fd5d2d95caa78aa3b9ccac2bf50312b0cb9affc841917554195ff96a5a8c8dc1942ac96a8e569fd1a42b0cc393a425e884194fe8330fe2044332a36a7f4427f90db7))
(k 7 12 0xbff4f04fe89affc1f60346c2ffd36424fe90e1a26099265b310b65f916cfe4fd0d4fb70ec0fb5bb081b248761b523e93fa2aa788e210db76f02aa793faa91b49f984fe9b91a4f3113d1a4fe8cafff1419eb91fa11fa37df988fd3acdf76e3148be60648efe5bb7954f152b7870d07739a2676dc2ddcaffc753091c1a1153e9ff11fb6ea9591d2108fae8723f6349d16f3a5ff8eddd728908f6efe9fd2b))))))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,false),(133,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, false)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := OMA.Board238.result
