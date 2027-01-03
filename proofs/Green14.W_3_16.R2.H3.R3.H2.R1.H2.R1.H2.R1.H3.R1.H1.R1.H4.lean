import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e1dfdddbd9d5948e88827f7e7c787674706f6e645e2117151413110f0b0a090807060504030201000c1219e2251b23d70e0dcde0cbd11fded3cf1dda6ad61016dcc7c9421ed82b292d84bb182f58271a311cd2c620d0c5bd26d4c328c824373335bfcec13f3dc422b5362aa6c2cacc2c4641af384c30b42e328cc0b63b9abeb2a4496c44bab9a09c509043ad563c513a394d3460b8a8b7bcb38063404ba9964a776bb13e6245aca5855caaabb0a1914f796854728359759869ae9f5a52975b53737d6d8a95999e928647554866a2a38b7b8d715f679b4e659d877aa7615d81898f9357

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
private theorem closed0 : ClosedState 0 238 (0x100000050004000040001000000000000000000, 0x10081119140111110000000000000000000) :=
(br 78
(k 8 14 0x4a335519c9a3e0a721010303eb10905029335884898db0187fe1434133a81c05c90140e0321294cb61bb902064604b4c4236cff4ea1cd07d82600c177a46118040a0961accb117f80a098fc90122ffcbad02909c965a9ccc74129043c01718cc8e4200602fe473d08c0a0150962a7c31f00e8c03192cb5e928742c2fb6d80e85abe48f17d9dfb65ff0748220f7b2dfc0b109542fe93fe82119d40e3bcf9aafd)
(br 58
(k 8 12 0x660a198070a19829668a421a1044c414504fd4d03b8d352348d0420ed86716624a2e0cd01a5809088e82046020388e8c664220a3c286603c0fd411a42c2321470f4c3cd1702c07464aafd0459b01ca42c0a33b0c941706c4682ea01f6820388c230346868b6cd4d1dfae07de199ace423e01c2303dde68127509482461e2bf4662d918f82756c8f5c0fb0c45c67a60a447f81f633b3092cc3e4b0520406ea0f8cd03feb7869638a0918fe30e34039a3307211d)
(br 48
(k 7 10 0xd5ab860e894c40d588c61ca323b345ff074c96598c3d088e331de4a2e3248412f588b93376605cc417410699a3248c3da63b0f1e23d628210a3f0c231086833239186605f30e463e0a73c1b11f7e98333fc688f2347211dd7023fc951c66aa0d04cb119b34945c3e9a738bfa5ee682397f4843e58877349f604cdf2128741d478f11cfe5fd04aea2c51c8c279b36afd)
(k 7 13 0x96050198ac423558e83a1779c905fbc411284bde12806c4b86475a331dc917f81ab10ea2303909dfa63bae2b474b10e86f9311702c4a2b72458d6e58e8bfcb1354efd31dd797134ce0d2bf406eb82e0b4d03f68b75abf454676180aafd22f78059281a0b458f2147f6a92abf4c403909dfa6017240b61e5d68231f10b4f5c10c7abf474250b80a1a5885810aab383563ae3fd9b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x100000050004020000401000000000000000000, 0x10081119142151110000000000000000000) :=
(k 8 13 0x348450b109ffc47fa941f12a87351c2285b0c0a858be40b7b085860b3fd81284c0a4fd8f0bfa0facd9425153354b63ceab394bfae8f361fecea1ec148586084258f17c84a7fb095ec2c3ac18ea4a0515fa268e72008021f3ff83e334840410e6b7c2c5f205bd8161a99a1f2387025b13a9193f51e9c438cc947092ad8ea078ea23e1250f4468a15fb628d23828b669149d44c2c58f3a1cb1cd1fdb)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x10002040204010000000000000000000000000, 0x10491118402000000000000000000000000) :=
(br 143
(k 8 13 0x2fa289c2cdfcdfa54e68cd9c13c68d2a909f8d9cc46f1bc3c1b8d5a96fd8ffca9c76b83281ff521f93587a288a8d0dfd17c9c8a227111bf349fd5675b184b331196b3e361b398acb59adc188135e586af1bdb1411bda8b08a629f772d8ab6196f61e3fdd98f8770fb3ed5e0fe8f62cc3e0fb2fe8ffed61c87da440d78c25fc09a4ffe16dd8e6610fee18376e8721f6fd8ffcc507f771c27d75b91)
(br 131
(k 8 13 0x2e449189d87e7f14dba7f510ec3b078be411dd03e162d7fcb670768a1b9922211a6e286fb12883a512cc81535a7ed9c3e4187e58a61f045254584a56186b62cb836a7ba29acc23fdfc534dc71f916c511b912d76810e43f166f22044df608b089a62889e21117cdc8c7b91354dfc1f13f22d61dd06c814b37410360f71dd8a2e38128c621897f44941d2c58b36d12f14ec491c98a9648a0cbb49b31bec8141c327)
(br 155
(k 8 13 0x41450fab58f1457d244b910c431252284e1c92d7d244b4b9325125dac8e68620449a5f3102d0494a9450cb1e04694fec21c92c6fb5f4903fa2512e2087e696ec384ffe4ff1064c9f23c4d0fe94cffe1fb8b105a42520b5c89994a0f01f866383de45107bb81e722fa5a48ee4b12dc273221dc3f21be43917c8a6675e1ccfa2837e81fa23d148ff333ff88baa0ccffe3113f60fd2e52f34956c07b1596b604ab612e1a99738a70c5c8877299c93e5a4b27186c261ada0c18934fae71447f8a68ab634996c56b1156e4426a3fc8a11411f)
(br 161
(k 7 9 0x1fba3044cc3e97221690446e2a58b3b50887c183fdae51fe23fc9b6a02ccd061b585223e0f91f27b089dd9db95b112519dc2511043cbb5c966513fd9c8513b22ca27fb386e446ad878880b6713a825f0f3745)
(br 167
(k 8 12 0xfa33451147c411f49a12f14ad96c3060be92fa3e8f8161f3cc37b7ff142727c8befa92660f8f64a629bc9c3ec78faa603fc65e8ae6edbd156ccd1bd1437dde189b6b067218a6f5b271f4661f2a43e4126d3eeeb68a31584b62706f61c3228cf6a83066e0df6921fc66c2411f00fd61b0c18f34eda86fb09ed6ec462e76c08e749ed413f28becba737dc68b937c684e4b490f66fb4501fb063798a7eb9258f5b11)
(k 8 11 0x411288e2877273700c33b79384fc27214d446e448445145390064623fc8aa78a3147207763e066c28a096724e9225837c53391096720e49c390bf1a2296920e49c299ca88c511384cfb9394b910726629a8a2ad81162a58452329a887b93031faf18465818a6cb6f0a6064baf03b413bb78b91d8f81972379da5e2c9841330ee1fd671dc9c271df152cdc030f8536f018898b270fd8c708dc8ff607ec114fc93f098a274b3983))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x10002040004810000000000000000000000000, 0x10491318402000000000000000000000000) :=
(br 99
(br 73
(k 8 14 0x7a150a77629fa8d8b3e16b3849b298dc58155d1382a15a25af84298f99c6c299c8b5660a3f92bc9b3d7146c2b4d9e8543ff8cc0fb8b130a63602b3c7b8a09f4fcaed2cf4ac2a6781f6529ec582b3fd83e6ed612acc2b67a587ee664151e86ed6359667b320df84e13d0946c1fa09f9391b330f516bb0ff6376b672cc5a0a1927a9f907ac52bbb4b6f2e4b304ce7443136d354c4b599cc8e31a50f3b52387fc4ddd2d0dc224d61813746e3f1ec4ddd1bb786e1515846e42ac3fe9a0e44cce332ff87f229c9a7211054777)
(k 8 13 0x44e4c765e2818f62a0b5ec14046b56a7084c0a9a608459dec130f9becf461fc64053387deccd8d311ec1fa313f207d97446625fd8b0bfa07d8330be43f6468fd9c4d1fb07843e1682bd841330f99c813ba5d180a4b0f83f8e6fa3cfece0fdf98b588d2b59d04599ced48e08b3bd8131999c0fdad156cec247a30b41fd2fc5f26ea3cfece5fa598d2825a51567fc5a31b6b5a74785f31a0459b5a01807de6eda69ae6b8be6d5ec478884b6acde530425cb11cdc9a65877c71bb3ecc15ab3664ab15a7dd5b))
(br 75
(br 144
(k 6 9 0x3b8efb4c333f587fb3fb081e6b0181e7b6f3b83d6f359d9f805531acec27cc37b6fbb3b87e584fd6d9b79a0783a17c99cec5d86b54d)
(br 134
(k 6 9 0x9aa62da2c0c5ca7cb4824fa5b789647a4d3f8a448dfc3164ab3ee46f25879d86d8f1364cbb07dc80f379f77)
(br 149
(k 6 10 0x4d94c3e09ac22f93d4d6cf324d89aa6963d896b61e458a5613de182e29a6d2d6c4c52cf96a9f3930c27e66d6d2c47adb0c61a5416f03cce3383c949919dc3ea6b19c1ede821f3b)
(k 8 13 0x3f12ce56b9c87cac930963c44935ca680fe99e946205ff2b08b3eac4b1e7323c0f9dc1472560f9dc6f95c872de6f16b61687c390d83cd64a0f8360f255b1dc5a1f06cd64acf961da2cd62db8c3c55a9eb49a22422fe7b71b08fa4d19f2ed45f6268bfae33300f1de794e378bad0cec36f1fae58694539376d3e26c982f90de9ed419a1f5a1fdb3c6d70c641e456fa1dad5866e3f1fc4584115b8f41))))
(br 84
(br 123
(k 6 10 0x36e1a09726d350ff67f3d355ca6f98a6d8f791699ab57fcb18af27e2758b1e22d8acb8f6d1fed44461d9872dfb94d)
(br 69
(br 141
(k 5 7 0xe4cc391d18a063e1c8981fcb07f15660a0893441628bfc2ab30f)
(k 8 16 0xca1834a3a6b8f88161b3f52abb35b3939821a8e517841f338e47fb5a8d81924bbec3f907c3fe08b05860fd23d826f90f0df21594c729d1262c6ab3d50451c14d71a89266e111582cd1d0d58ab30531482b30f295c660b581fdc3676f011c5358f49dc219c447fb5a8d82f9708d76fb55b546ad1e81fd1167182dabb1d6f1266d2d3047c6b37a09965362d9879d8ca497a9bc3f9f514b3cd5aa99963f3e9aa7d3fead4231e1f846b40c6ae59f48f791f4ff67a8d13920b79591efe4d13))
(k 8 13 0xcf56ee1999d04cbb327cb41bbc98a56114b1e45a3c8b72c3d07958f27e0b8dadec55a9b88144b6889129a0fd0766619988ff46558b43e41e328d6c599045dc63572c392b1f844c14da307fbe551ad83f462a5aac674103397674a065286f9458360f137147a760ff71f4b4623c1faa55b09a27ab169042d03d041fa079ff4354ff68215b56ac5b4b86260826609c5fd7f0ca6f98fa302e664923f19ff43105fd171fcc4cc0fe301efee3a30ff8fe1c904ac1f20889465b4d07e8110fe8e49632e8cb482b3a523)))
(br 78
(k 7 11 0x3b316183d3b0e40c2535cd03faab094d43f08e4fd3c9ff2ece3c19b0eb43e474100cc32552b3882115863e76619284b4a378943e3387c9c051287cd482759359766ee2085ab6b672ecc0c0fa2b3586b53f7b)
(k 8 15 0x29e966f749ab62d56c1fa0f46a18d28b55b18ab49aa64a0d96b8a07f4ce4e1287f2c6aeef611ed5ba6711eb525c35589247188479284ed56c3fda6c4acf4a339464d728778603ec1ffb55b07e87a356587acb0f4ad26afdbb962ff9b07aa635b9498e65b18801b38880fd3559f0c0b5b1e30d36cc17c83c03ed1eb67307e86247050cbf3ad67b57b2d003f68ed50461a3c784a00f743fe61ad41fa5aa8ca76aeed2ad8d5dd1aaa7dd61adab48f1ff5868eb57b30586031963f0307e87e5a9682dcb1fb55dc06f63c6d43fc325679f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed4 : ClosedState 0 238 (0x10002044004010000000000000000000000000, 0x10491318c02000000000000000000000000) :=
(br 99
(br 160
(k 7 13 0x8256afee94390317604ad206fc158d68b5fdd280cc71cc0da8360f6a45144d2afec062d4e58ecf8157df98f3db6f85ddbe50ba6fd5294e2ef28ba8ff37f899288babfba510cbb02147ac9b0fc8af9dace8c91ca6af8bf27e847de3b259fb78a618a3b5a90865db531295865ad4a38a541548b6b45125a8c2a035b8f)
(br 80
(k 7 11 0x39014ae3c25d280c4b03fd16459c84ad64fb47c87fb06cd90ac5fa9d4d9e92837e9166ba525014a35287e61281bf654a35287c2188d74621d2b0c4d9b86b9b28a1d4ae8ba4d997b75a23fcfec24741)
(k 8 14 0x17e47f9b8ff6105575a860298a050fe51cad399fecbf7397d3a2ee58978a6e5493acbad4303fa7f07fb1b2e9987fb28c9dace109f156c4d518a3528654867865b476ddb254276b32c07db0a182547befda5f659b8ff632ea50e6ca93980a52a8daca943ad28cfec33bbe0b68fea02816ced1b584ab64e378de35814ad033a1e496773ffa745b6f9b371ac73390ac736b9d1ce6c390d9adb4ff623a2ca36b0c48f4a12ad80ab589b15797352a8ea50e3c4b87f28e0ce958652a8dacb64e0d682c27fb93)))
(br 109
(br 84
(k 7 13 0x450666fd2518fbe64e287262e484b8f3b1e2694a8f08ccdfcdf604367a5f323fcc77fb50a507c6939020f5d1454623fe9463c6bfa2c986b27edc20f2505d677f23fc2e26998ba0303c941f62288f3325d56ff8ba03f51421b3876660f2507f825331759dbcd57998ecb7f476d)
(k 7 11 0xcdf66fad46fb00c1eb60ccdf6bf1a07fd76700fd46ebd1c78a50963d9c8f5a11f1a4e1d01f6a4ab65a47823469984c99d143a21aeebc79bec11ffbf36ab1143bb60ed29561293abbb666156db1da38fada914e19bf9bec5d07c8ce736c2fb7f8d4d174528dfa8a198339d0f2536d779cc31748e3381174dfbe64c84af10fcbb50b))
(br 114
(k 7 10 0xa938cdf692ca138b823fc9a7f6d6105f200d0d9c66162e7149b3d0cc3321f197237dad87a49284707f5dcb9479c843490c31e8e5b25047738fa92fd1ea716c8fca6fb4537c5b728dfc7648e536e45f98c791e4d0cd4bca6fb1d)
(br 84
(k 7 15 0x1bec5b18f260a5a926383c7d942303917e807ad90cdfa7fc516c867f6d8f1fcdf61e9c61e1e83e94ff6a921bec7c9407f4e552127941194525fcdf61392a49511f037ee286fddf9d37d1eda27794fe6fb251707c729ff6db41bf447fb9694fe4b6a3baa43f2629794fe6fb0fe1e4310cfe2e1bec2883cdfa4ab6295b46fb5482fd5ab147f6d25478f45)
(br 89
(k 8 11 0x650f80fd1ddec741f144516b93c68a307e9ec74b40280d9423bb88ea21bed2644973271e063a568071e01e58038fc514b1a6d8d65651d7c7a8a2d4837d87c9c3a46a2858d6289e9738a1bed1e09dac6f10e6cf49bc5a527c86fb4791eefd1ad8a3d37e9fe45ce281879639b63c23fde76a8fe91449b3ded007edae882fd9b36e588d8fc507e47fd482c79bc63c4791f26fd52edc69cab52d9d0f25)
(k 7 9 0x2502d1437d85c1bec2d146f8df679da85928170fe088f450e969be37da3ea5441f12a348d0df69303a906fb1d2d37c25b51fcdf61796ce1e83cd61885c6512a487f041f229467b1d2d3051a1bec3e257b0b4b52537cfe6fb670b27))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch32 : ClosedState 0 238 (0x10000080040005000010000000000000000000000, 0x10010491118410000000000000000000000000) :=
(br 162
(br 140
(k 7 11 0x12a12030cc2cc63ddfdca1279d354c0cfb816174d6116c4532cb8623d37e8660be49ab602ccad21b05f36f2ef62bd6c5405835340682e5ca6561c4903416fe0682e540b3308a7a655b8f)
(br 146
(k 4 8 0x11e30a3fac2f01adae72fc782ec3ae4d)
(k 8 15 0x12f96ea651a4470a08a76692a85c04551fd6a1614a756e2e9a14833870b0db0f6e1aba274bd5a0e8580256a4b292a07a543f23b82406874abc6e72903c3e5e5783c2e5c2da54bc5b19ad42c1dad6dcb0c62fd07b3c6594c9f601ffca1f96d02c6217c81d0fc3b2cc7e32f6e0e26adc812071c559919449557f07dd49f207e465631351e2fd02e9a0120435b65432897c42f9132daeab62289a01550b8021b6a7a5ab3c2a85ed43f20581c2dadd54169a0cc2c2e55016d01c550100e62038d2021617b7971b)))
(br 155
(k 6 10 0x8c2e552187e02c8c5516c2d4d34541f0e8a2011714a1500a98653381204027616220f263b7298449b8e024aaa651cb073a41153308cac6021d6f4c0cbe58c6b58f2d)
(br 141
(k 7 10 0x3a012e9ac7a318f4ba1f3717c9a3f17c9a72372f58e4d184dc81149f808787a1953f2b5248929a7200744fe47b2cbc8f30a69b8181e5a96cdc26da96ce400216729ad62a358f4ad370dd964d392d)
(br 169
(br 64
(k 6 13 0x7e370f26e0e00e3d1cc48ba3dbd870cd7c393f29ca779370d0dcb407124f48916cece424a9af74c0d0b82cdd340ca940fd0cdec74254911)
(k 8 14 0xd0f85c3f2f844632f9bbc8010f8695a3ad21757c7e3709445240061d9a1a5b2485c0b248861a550045d7f6092b47534870c712221c80cfc0306af94e3fb08020d5f3705c120956c2e0e6246e2e9dbd8ea6998030381d7b19c4a0fd0cc0444a4116901c5f089c9e607d7cc74e6ef262003293cf5c397c01c065249eb001a76379370774a2487c49348ebb99e060685c24442f8e8b69234c6e09e7174d19))
(br 176
(br 64
(k 7 12 0xb0b85b1d21c2c2e5e0cb1d8132c3cbc3d1b83a2a1e86686061bb2c3faca72fe78becb2e8435f392f596a72f9bbc86872c70f34e63979b81d2997e583886248922aaa018b81997c0886523d2f868860fe96c85b5074cefe169a00cc6ca49019c6a1af8518d1b8ed9434670a69c5b1ec62661483ecbc6b5f1d0133a3db284a7b291711)
(br 78
(k 6 11 0x1732d0c171500f2f3ce597c3424e38dc5bbc8bf2c1c2d90dd263c71b97c0bbc82e432fcb0305cb67f4d224c6872f83ba510e3443031e23a0d09cb11)
(k 8 12 0x1c0736c470c039b8860d0585c0ca407509fc650a88a483b1faf4230e5381a5ebef201c2a3a8182e0abd9d8ea6875218182f430d1c63b750750c0d09110532921c2c1dad112dde49a29c74bc1f2ccb0a9960629543960e6583dcb030a83b28a072c1cbc29cf02e5b37219ac37219aec40229cdc34309b96f960ef204a09cb5080165d78706e52691023b07075af2e9c40af402d221824063bcbe51131)))
(k 8 12 0x7ad30c66e1d9cbc87a693c80454691a404391bb4cbc0c8f23f1c61479b8f2639b8e52f960e0e4fc8f3708a73965a1490a1d6910cca05c2ebb0c198685d0a13f5a63b1e222e83bb282206a6a1c4813961e0585c03058050c17068491201653903409cb13584a76305c3ac68682e3cdc09328ca2fa60882dbb568022d6332d1e226e0182a790d004b443a3d9444e42d16c474c2d00834f4c417218861eb4d34545b32c6e2e061e9964d2f9c87a078f72cbe3cb19b868049034ab63a008871a090d04a0603d9c243da517111999))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch43 : ClosedState 0 238 (0x10000180040004000010000000000000000000000, 0x10010491119410000000000000000000000000) :=
(br 162
(br 178
(k 7 10 0x59543a1283e17194f818db0b2a81de91905c3ac20e2a8caad9f0549216b2092328fe927c9fad53110665e248c85f1e6d8bd4c2f3507c49008b83b04bd8047585344f8aa5ef35327c5f1e1d8068265195646501617d)
(br 163
(k 6 10 0x1d2a86a7299a080fdb68aa0f805965dbc5311264af5302caa75ccb6825330b4d73c254f804aa2685802c22a96cb8b99e0e834020ebd8365b2e0d81a1db79509)
(br 173
(k 6 11 0x1059953f2025ec92da0fd81987ec2c6f4916b4841930242216651b0257b4a8b51495013d024da07ca5cdc4083f7d607ec6117e9024f85fb33d6da07c8161dcf15)
(k 8 12 0x22c2a1fb116036e00802a605a1236299ef491e0f6f41b978706d4cbc8702402cf631254edc1e8b87a8a1340c36120b8740ea6e78ab0c98d2458dc0fdb48927a2234916953d450772ccb9b4a76ede5b9327a2e4a0881fb74a982e11cf1e5032e1265404ca83f6a618655e47940cb86145049022adbd61b7a415350248a478bb0eb8a6075b45495091b479971708f29b6e905cd40d8f42d0fd8b824330ba2a983a0e8a8245b1e82d14a50c83fa1ec78a2015317614d3b))))
(br 134
(k 6 8 0x1d8a80bdb05c16c21d97a681a6f33c3beb010b45c3b154f1845e2d3cbbc7593564f2a6fa6d83b0d2f184590a979e5f4534dc7)
(br 78
(k 7 13 0x9205c4d09e733cf094790e7bd3c1161766d28f248650e896cde69ce91142f1e408170af385d983ac29b7a2f5e41c896f534dc07585fc5e7923d4201ad20694926df3c5e79a718c0d0bc7a7801f4f388101f4c780b1d614dc71ce0779d3425e5bd00d0b9d8941996c2c76cf3c03b321e81f3f482e1d8fc711)
(br 85
(br 122
(k 6 10 0xa7531bd1e278b54fa4252bd0253808954c0112e7af6cc69148fef10a69d4d660b8761d1e5e1a452a62f58e76298f9f)
(k 8 12 0x598b5a42f8f23de403154546b14db40400818762b7b0e00ca60203ec1d6b074cc242e57a4dde391500c2a0a81a01cf1799806156b57f8b21e812d61703168813b15bd4f264725316417032f457acb319ccac2f233a9cb5f44581a04146bc5499819d00e5c30f5b68c21497b3366f26e4f8fec24797829bccbda44f819487fdb4f88a172f8f14d3ef34e154021fd002172f3302a032f185e5ac5331a3cc2fe9e30806db30bf86561797dc7))
(br 64
(k 8 13 0x585e2e06195f5649f11006a60ec0d45534d14d3c01a9be8b229d1412539269a2e062049d5b3b15bd00e7a150c29a796f1642a071356cece905c953e078e096f4611793fcdc2f0ec533e22da14e7c45166f6252a8ba680d090a8d633174f05945537d0ec2d9dac88a128b8180b392041fb3b15bd2f4dc4f092a73e23160a6765117638bd0b408a80b4d0ed3c81c7195f5641d111b)
(br 71
(k 8 13 0x8a093280249590042a0ee141e2216055f40b114102c5a2ca88953e32808b8b34d3e82d3e93da4b330a6de8f2630a674dc128a6cc442997b3c14d9852a6220342e9e59075ec17252dc05355fe1d89bde26a985a2c85d36f4bd2988f4c58410b88882170905d441514d023b110b0b6490b9d8cafa0b5903741290dd8f6e0b011b0dfe0dc2f6d6e045a4821b844a4bc7d0bd3c9a03ad3322929cec454c018170353eb04a293aced4c4427c16762202cec54650b82c0ef61c035e82e9e01854f2fa0e96e29174d1fc5e4d37616d)
(k 8 13 0x33c0bbd33c012ce3db82ae38389535858881700d7aca98b22cde89a07c72f4058b6f53e0b9ac054c44ec5920a88510454e4c1642e9e2285d354d7a4f81c038e058ca3e17113b2f4762a8052a5b5339154013b1242ea23a3c9247975c381d004a22ec24082e1766228022e4953017660e85d86f534171cef65500a48024c8eef654497f0e5ad3c379cabcdce92f45bcfb307624d793e4d65b53118ba5)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch54 : ClosedState 0 238 (0x11000080040004000010000000000000000000000, 0x10110491119410000000000000000000000000) :=
(br 128
(br 162
(br 188
(k 6 9 0x522ae39bc1cca6583e9a126385cde0a45ced1601e0ff40bdad44d950917c8953b3780f0d0e801954109f1)
(k 8 14 0xc305c2a920a81fb3b41082170a9dfe2fd32c3f20aba41f9710246de41b114f54c612f88a0ffc272c450b854450b8757fe9a2283ff4a848541042e6635e501185345fa00ff3d1da292a3fc87fe13d2064aa154121e86e041fe1e854767f907a1b07f99fa3ff01e50fcb6807fca83f66d0951504af88a1504b087aa63fb0f5ca04a687e76407e41c4103f32a1547f60fc87ecf455254246c038f72cc63d81b090380b097db71c3d2285c1205527bdae074fac21eafe38095f1041d09614dcf))
(br 102
(k 5 9 0x718b0633093e46be9c7184c6e262082e202104071c6c3f05449a77135)
(br 82
(k 5 8 0x1a17cb6d3331c6c27f80d5fcf3500dcf5f0032183f342da0342f4204abec1f997cb19)
(k 8 13 0x6aff794c352981a0681b6e58069e81cc4616d0de3996638a86a15078680cb6e5b1c0c038372c5d80454060e83835c58ebff7f14c079a857d83c340e848388a21abfc0db45d83833076d53cb0020f0d2ec2e0e15710a727838544f03310de3978014c8bb070ee1f90d35024bb204cfd1d81fe1a1f96dcb00e41218e9311add8081a8a0d4041a2e09feda3515710aa95359d2e26200434c65f0d79606af98b681fc808de3bc8617d1853c0d5f09e7d010357c3d06854c410404450d5f19991f461c729d7db429c05f41268c54a70d5f35cf))))
(br 104
(br 162
(k 7 10 0x340e2e8dc0f86064ec4a12b7da82d251e46e322e01cec7e1e81c94540d9d83652122a85c821d03c1d8a6541e0e3dcb0efbc0400b6805f2321f907f79e6df7071e81d2f8fec03fc3ffe96d03a025f971bc7)
(k 7 12 0x7629310410171190d8763f3506e7103038342090ccccb38988e3161b01f102a7e36e380d6900c351549711b46a03834672dfc2c86a0e521d8b20d295f06a1b3b12b88072917664a73fb686f1f3c53e78290fc9b877960d68b0125002ba1b3b710e237749880e37190c2621fc1cc232da1bc7790dc3f388526e62095c62c71144038e3602549a7713452e71cb352d))
(k 7 10 0x16804710f16574650a9b80d712e81517069b8c859710e2cf5d3b12ed625e04f26e520345a5d712042a6f32621e44ff3700e86e88b5a403e88b5242eaec0413ff5d14e51779718b14c1d9682eb22c87459265e4ec05c416402e25f3bcf1b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch62 : ClosedState 0 238 (0x10000080040004000011000000000000000000000, 0x1010110491119410000000000000000000000000) :=
(br 128
(br 102
(k 5 8 0x49348a8044d15848e846008d812150095a088f528cd247b6717ee52b0117)
(br 157
(k 7 11 0x7e0ec380e9068c023fb7d13cfb9e249c400a0924fc494f23c82fafe10433691d066237d278b97816e8c0f1e491d28cbf0b80a095811b69c85b3e93ffbc3b4c83a6a0b91e786a1b05c8f1c0088c5c1b1d2b086a32d82341331d01e392317d94d)
(k 7 11 0xf85c6424a1994d4091b1c4493f3e9348c1703e1d0104c382e9e7d07c3a288ec5d341c1965e3a1201062fa1f450c43218864a51e18e58b8029216c74331b48bd98f284644923174d0301f03fa2f903fa33bf411259404268f8024d1d090f4410123d35143b32c92061bf4234901c12031d8f5ed3404e58f4031b4e297e53b01172b)))
(br 104
(k 7 13 0x821e8dfa188cc322b9510454188ce841979159b89362060a34a354f032f21ad09bb2c3b14958385f15590170e14bf856370acf4871985a087f331fe95240419a085c010b9e86eca672d)
(br 144
(k 8 12 0x659c46e392841f7f03e0e597916ef8017902dfc5f7e00c5a6e03c38cefb2e1c50cba4fa240b013902c2e09329b82d0a9b9742d393109a72269b8ccc83e0fd289a321b99e008b5c46ef3be1c8dc6883f2e237790ca6fb37e0e41dbd4d3e8922d71024031737978b02c37290e40b179b8a8fab225cbcca5a4602fcebf0742f2e5e2185c12ce3482446008389ab21f89a722a16651b)
(k 7 11 0x1466fe58fc97738dfccdf738c8036d00e5c164a65f4459008fedf4850e46e15a332c1c38e5ac8e5332fdbe7d3117c6c05e41b118d43d1b818090be58160b949b8380b1ee5ac86d711e87e162afe4282e15a30542e0e05c8b96b2174363d3b104a495429740b1b3f0e5294137012b05c7d3d3292ebf672d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch68 : ClosedState 0 238 (0x10000080040004000010000000000000000000000, 0x1010110491119410001000000000000000000000) :=
(br 76
(br 96
(k 8 14 0x357f0026bae32cb4561111622579583e45f32c115f3117e2c56f22fd08c66191c436330c81a01351fd8fa07c836350c8fecbc1ff4b64371a8fedfc371ca2c321b7906c0e0d81c3c3e3d1641aba562d852710d29c49a58b1583e36127a5963223ce2962ccb31023962c8b422a63665996fe2d2306e523e9e994e25638b1cfe2b169adf9e61b912222b9d0ae1c5928c0c5e4586de4222b5f10412179e4fe2d1fc44c4322c8b48c362e86caf2c5f3f8bc2cc491a02562d3597)
(br 128
(k 7 10 0x602191549e068c8be4f03e6243a7017917c325635d3c32220020d5f27e780e27864340f988a66a298d80bc81a024f30e02560a602622b0d996320354e026ba794e33d2222fb08e335f2799a0227aa8cb1aa799635a71f14de60ce9d7c3580422621b15e58e8be357d2f)
(k 7 12 0x34c40d038ae946b99cc46a1fa9fcc4933d29694e47e85f629e84f72f95f987e115396c6837231a80366a0874c4030479cf4ce0cd1faf30bd291e9c7a4dfe0c4a764678b422522fba714bae1a8afcc310d8d69d7c04658ac1cb204b0c34672fa9c046ce39b39632f677c6ce5bf9b3ca1bfc2fba71119)))
(br 68
(br 96
(br 134
(k 5 7 0x9e7d1f9fc151caca02562d1644690e1602562d97)
(br 188
(k 6 11 0x88fa0dcc55f7e600cdc114c516062d713e8453111b301c222b87104122c80db4390181c9911310120e59204b46c2d2306c0e112bcb)
(k 8 15 0x1de2b0532b961fd8a62b17e895cb05a40824446d4c561f90ff962b6d0b465117383f65d393c29113321c8f4394c450c2ce88b5f4e4111bc0653391640e08ce7445a11cb710dc727118ecbaf3587ee20a6cd966e3ea3d9608a99c86e089c822e332621b8071e870d70201b8e5b68110fc9b432be844e45ed99b84508d9b8c58e202d32e36640e582c87ece54c6c1b1b9c4ade40ddeb1c5601cff962b6d0536601e54d796223a85a11cb3713ccbd1196621b79168431b1139d9)))
(br 144
(br 155
(k 7 11 0xca0aaa83f55468bd640e979c43f46824a404415388d410e978aa1767106b43738b29684114cc82a0a916043fe0a81c536caf424110ac0822073b7b01c2aaa678548c330c7cc5e53a1c813cb64449a2fb010b)
(k 7 12 0x870221a8968ca021b93c09110b0890b278380ebda242c447d591c43b651042c030e94808114f0442c32c28e286172e80cc9882d7b1793d1a011ec0216348010b4d2b4ca7149a51a46c839646c8e889480e058888a1171154026ef2621c8dc7dcf08822372d04411cf1b822e2f201e166fb31f161489a161c8d639d9151f4e2b21f4e4af3732ce237972d23))
(br 104
(k 8 13 0x19e38968ac7115888561116cb9e6f12a9e2118d036224581a78ca672d0e55e27f83635810e4f43f1cb88463329011645618a2c562215aa8b2118d0ac4ff408762b01b88362b0e48ca40415e596cb8aa010e31f328b0d85265389594e4f3579d10048d00d38fc00fb803e25629c051a2216422f29e538729e111f8acb7a403d289219ac40c373c4ac1cb2083e26622160568c0e590c446341068c0c8b0d8c41c33590c4511b114f0330b49a083da519a48091619c167e511b03fd112b2dd9)
(k 7 13 0x298380c223894cb40700b3c352d016628b02c6c445f629c22a6388461c0308e59785a658ac041b15888060cc2c4465bccc4208f9543a491b1543a6a021581236352de900085c12db96663105aa265b1d4c6c872b02caa6a5ef208fa32b438440ebc63d342caa1246c1b2b04456a614cafcc219246c4607f4ae1c0408a9a1c4d8f4f0362b8f2dd9))))
(br 172
(br 44
(br 134
(k 5 6 0x10a60376379dc3c2f016d2023e1581a01d163)
(br 162
(k 5 8 0x1975e073886c6e5786c222a8021a175d0ec037157816363f26059e71a011c436371963)
(br 155
(k 6 9 0x5cec3b8d07c2e12298ec198cc085888a68d0ec2c120e218290952a085c024a6cca61ca4cec2c04173e8733e6359)
(br 169
(k 7 11 0x4f0587b1f01012170a97c998ca79f01cba2f8882e11711b80f0242e3e072661a358c97388e46f3f4a6c81d198685cbc2e8473c11711bd989ec6388dc733f1e2c824096b05cb25785b881771071541a591c45d7456b8cb63a55132e22e6e388e4eb379f1122271224e4eb6c9bb181a170441a76039319)
(k 7 12 0xe2110f02d740b009b8160d2150f2e90c342e03264693ca7016303cba2e845c40d370348259399f1640932858121a0498c729341096691db881a633918cdd26b60a65ce2389b8e3262e0742c2e0b8082eb20cddf2e511403c68d0d5d19)))))
(br 104
(k 6 10 0x110d53cbe37f837314586c562f9ae88723732c6e39086723799310de2c360d8dcaf64370ce2ccf1b9c408b8f4988523b1bb3)
(br 128
(k 7 13 0x377a71005ae570e0da987e6a0684402be0045c550c804372c7d47801bd35cae1c06cc81f1986c586caf0d95af83e170815ff8666b21deb686695990d07c2e0685ccc0d0bcb8c71f0bca95e594ecb4c8d7162b0058e36a619a021a00b2c5c531f352f0ac2b030be561597c6bc7531bd9)
(br 96
(k 7 10 0x3b01b5d8e722b54e6e6ba9dc6cc1b1ca980b3907e5021d86c419971cb0a7bd04b020da2ca4dca70cb8d99161b15af87219cc86c711915e5cb83757d8045c4ece4071e0180e03999fc3f602cec3b0371cb6d)
(k 7 13 0x15e370442ee21b88a110bb8cc84085d78e252389d8d81b5300d948954c441bbd06f2c3f23289e16bd02c473c0df583f2a7569b80b1685b32620885ca7018b0b2010b168d816cb334234e32e3be2187c2e08858745a4680416388dcb416b88dcc4058785c6e0b8757466642f8882205c161e0fd875aef45d5d85c8a1171004751f19c2e3a6f1607602162d02c5c011d1b97)))))
(br 128
(k 7 11 0x9f21e02d35ac110454c460b5fc450b806540d2a85ed4acf49901a2a4601b6a7a004124f95aa5c3c2080802132a56961249a16188acb418949249a0219031541d2481c03d0266822215a68589207124821e4d1548256021058c2b532d1b)
(br 96
(k 6 9 0xccfe31d966e0c9cf385235e5822c71587e44115fd657fe59b8d64329ccce77c5314e661e82dfc0588b5e5b6811b3164222b5f1b46b3f9880e3601918b207088c836072bcb97)
(br 104
(k 7 13 0x4a3fa50f378c7d191ece79e18a517dbcccbf1870dfe0361d5aa717d822a747e81a538d79623e266163bc11cb871269c030681fce34410f4d6060d8c41cb203fa6b3f9888a78618596a6b2923025b54920d2882623c42cbe158821e52660245801c314634650bb38d8ac0ff8940b01332d)
(k 7 11 0x116b3f023975e17c179641390345a2f858725d078085f009c9d66e6205f3943104521e5d0d19990dcad0446e165fc317c0e112f65c6e9a0dc750f57da86f2e925e8221f94b94c5837af0dc5f39148370b010f1ac35859c8a8173959230590a90222175e044811fd859f8be0b1645aca72208245a658385a1759059192faf4bd810b11291b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch91 : ClosedState 0 238 (0x10000002040005000010000000000000000000000, 0x10090491118410000000000000000000000000) :=
(br 154
(br 103
(k 7 14 0xc6cd621831ca83c3f297145b41c12c6731954b818661e6e22895ac1ef8dba661280cc4093240c655e040d8dc44510d8386e970fdb43c1286c474a2888ccc4512988ee32ae1fb01e221582f516d0709651311184632af3a1691e191108d5c3b288389603f96d27d833d607c851b8c641fa31d1951841c03c58bbeb1d89f6da1b790371)
(k 7 10 0xd8366e819085c5b08c33463301e0eaa4c94463332c43c5c942b9621e160867467312d4504a1b57034842f068120bb1330122203deba76d375c40c12bb824a758b740d5c641b28d14a3250f46e56853873397ab82e257103311f))
(br 149
(k 6 10 0x2a83107e8b9282b01a3c62168a4c83c0600c3c96561b19489a78f02599a5469840d031901e0642920855d0e108c5c4033727442312b1f)
(br 114
(k 6 9 0x572a6d5d3588a4911f2a3a095240ce9e541b8b1d1102c9225ca595a32d8e818951d0d37)
(k 8 14 0x1183b574501c942b9f8d811184dd942492b8818052ae07d70e1284a4606221810cca8940dc477298ee0b891c51612a9818881b4906c7c52aa6041ff1181ef63a7e003a71947cc814bb8ce494eda088b406362e87914f589fe71038b37630c66107134617103ec25607464624d042a622309583ac907ca4877924b88185624b891ab8495706d1d072181abb1e0f81e071255c74cc0707d5cc4ad30c1f6907c3b9233a4b88d9fa880b12c230f12a2e0f031d046a24b2286c2b031f5709517032046327f87914611f3709))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch96 : ClosedState 0 238 (0x10000002040004000010000000000000000000000, 0x10090491119410000000000000000000000000) :=
(br 84
(br 152
(br 115
(k 8 12 0xbd1823e32d07f672d3d03f620b8fe3e621d0b5627198877df2ca111c16170ff999a0f02a2e1d05d187dfcfc031a4062341224466a0c442062344a8831033aca317e4a89ebe86205c8d4a02ff7b1f331ae3e625e07fcf60e8bec288bec8c0be45c3b4a31a38711c0b97998841aef6665eb11f00fd1987cbc1f9307d9c17461a884627a9e095023a658f681092881812510541fe1358903e5e0f859181ee103ff62153d4d)
(k 8 13 0x7a8249059280b118d88e1f135254431248ca8e0bc9a1ff22c8c32511d030ef144c68f8c28d1b28461d9a8063f8b0c43b9607e544bc65d19342c17c87c17c989e928b93e17254a2328d86593486c481ef18818f88e206548e965117a8b933283e4781031d090a23d1718c7a161f49f1e1b8fde40d85a68e83d4b08c6c0b8853c174d51491509e4d21cfa4f268fa881f2b02e3b0e77be82e214f0423e0ce842e3a9a063646dbd8703e5eb151a79defa07c2c1f3d4d2589))
(br 104
(k 6 11 0x6ef24a06c6ef2218ce841d7f19450a48a81d1087f421298904d8819961bb2de44f43d08354f03fa17cb1fbf838365d0488e2ab208d24c30a86a2317252d)
(br 144
(k 7 12 0xe8090851f466e0632f4742115c46efe02e6e663113cfa425e060e871794bc582e1f28474d4672487c3a420e228fcfab208a2a2e118d47c1ab386a163a9a0242a3a1e84223390fcd48f07fc211abd87aa22371452d)
(k 7 12 0x7d1f4541d6593cfa0e06d531fdbe8fafe2272c19c38129e3e278b9f4bc0c0b9243e1d0711412048f82a078f515f4f73e8b819581445515f4018a8b8892feac47c8914312561b40f0dec918a82a108cd1419878494a8f1703ffbd99d0818ea68090a8e82a925a12912090cc5c090e47a8b62061bb2c172b0dd967da11243efe0e0248b96b205c9415490fd963d452d9f))))
(br 76
(br 96
(k 7 10 0x248d8b2ba1a8567a5f2517c07252eb782faee19e41f9a97d245415d447c231a8be56ba038903e3d65b38430e0f40c3d255b05b03d739e9d0ebe220d9962921162ae11d1aae961b018f8486528ad83f2f410fc6e1214c445a29819e847438c4a733115f45)
(br 104
(k 6 8 0x8834088bec0c1f8fac825a55535c8fd0ffcea4250d524b415448031f090250dbce89caa7e91dc7e03d91119)
(br 152
(k 8 12 0xfd3a530943a40cbe58b6191587ea7f303a139687074891f350092b9d438ad2bcb06e2b4507e24d65f6c4f29fcc4f5303e1d090323e0c8e88e581f4f29df4d4bc557988252c3821a16bb3a9d3c090568a09352d1621d0900c4464048f8221d06c680d090343acb11190811e848f8753caa048d5e65a2fb32c0e849153cfa0772c44bfa42280d04278f8481f096503282092903633108650411510743e1208e5b384a5508a5a552b114064214b2cc41f193dd9)
(k 6 8 0xcf30c95832222781222018229e3a2e80c340d5517d85f2e8681200c253c5365888f872a9c0d7c0481e58e8be357d2f))))
(br 68
(br 104
(k 7 11 0x2a41d12859623fd48310dd8a78183f1b8587f5214aa24b490e87d3c1c44e58fc01a387d3d6421c0fd1b00cba662e988581d23f4cc63520e8921d1b074cc1d314f11046352506c4635492d)
(k 8 11 0x221a9699e11168becf313c22a6870cc0331cb2f12c5d228c411048eb481206f20b40c0cc742e1f03092083115859545a7bb20386c22f0bbd041104764f4371ac7a3719a287c242c8b4234e07c24cf6200c24072c88a22ce639616a24120ad2454d67c05a48163a2a874350b4d11a4202cd40b312505d123e1462451151d0706e711ed286e5d0de2ccc278bc5c3a1f312a4a34f0743e5e420612e39cb9f0588a1a848f8e2fab21b9246b078f4718f118e237211f49a1c65e9cd5141a8dc543711ef2e28a091d2db3))
(br 172
(br 44
(br 134
(k 5 8 0x6683c1d0f838fa1f5901e3a1f2e86a4c0d2cb187e1fa245f605c943f1f2f57)
(br 78
(k 7 10 0x209441203f61f906c030fda07af2c0f915a41703930224a031123a82044fd4403007d23a1200fac091dcb5701c3e1ba2574324dc440e4a092245883f45c1206c60bf9e715d00b018bb8838063ac0e2c05c0c5d0deb990948a568840c0d5dc937b3)
(k 8 13 0x39313db217d812cb2f14d973eae2f8244f633717c82635d0b6174518c220f252e8ae07018e863252284a031f07d74570386e072e818e9980bb28161715450c6ae112505c2aba01e252f5713c445112838170f2e818ec7c583a371446353658381204c9866c66597e7c0c6c070d8dc0f81c9958a6115ec5d22d4bb89228ae916942cd9c682417a1cb38d4f1142e09a905c8a099f0321)))
(k 8 13 0xb4622f8e88a3117c74bda40be5819978eaf8183fe90442ea6228a7c2224070e531d4103a0f8063b0fd20186d4c24210c8120ff0948a6396448fca64494c7fd205c941b848f979aab812044820957531fc9714406da18abc080ff189043f7960cc0d7e7c8917c0c891b80f44cb0191e3337d963094071d2e8ba1d8f0dc0f85c3b2e638b33034c9370541c38aeef8c8e222c0cdc1f0700cb20b86ae988595d32c1c596b01e6f8d0487b97033738908070798dbe9e1694e1f9649b8fc250945c8ae25f35b3))
(k 8 13 0xc82090b49a7d0b42d2b9d154a2a67a034747abe05c0c0b4e94ce34982cbfa058ea08314f07c64aa0ae3c1f1918859e80b278f89e4d1d091544f0c8f88a188f85e5ab8110ae7411530a33a537b3d06f3a82088dc240b07c247a188674ecf965f9f0fcbe09695541fb2cf1878f03f4646310dc4914b2c0ccc2c250a844b20d884620e4788462069e2491cb58c490e83a5d0a80b5d0e8786837990f86efe062e87c1d0f9882e384942c3a1f8b03f1a0321071ac0e0c9cac81f2fe83f4e1d4d03a62212db3)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch112 : ClosedState 0 238 (0x10000100040084000010000000000000000000000, 0x10092491118410000000000000000000000000) :=
(br 134
(br 162
(k 7 12 0x16948af6505918a203fddf0203ade1fb2a43c2c1d2900595a4046fa5f022a48c12524383a9a16651b02d005f4be0495652542c54811941236268adb80b16928027581f2a35e369499f3602c7c1e01c73d)
(br 178
(k 6 9 0x69fc170d336530d2f0340d2f00496f2153f040b48f564bdf417986041eaca987a1501e2903605a40d3d190f40b15db9b4d)
(k 8 11 0x51570682f0d0a474041482951299eb0846515785a0b2501b4e525e28817022ca9eda68a6b714d6e5e8d0f4de51118543d1956e3daf59610b729d0b0bcc0ff8ccbc04815b8510f3c9aea78127f9eea7530f48123eb2d7d0b40f08d5e9c576d09669204575de406879e4615702fe606eb83f4e5e2dc5fe604855320d83d669cb7241511896230acc94416a585a363c8ac0f58f2184a72f2302cca961b57533f)))
(br 144
(br 122
(k 8 12 0x4e92e1ece9b8060878c1f00c5cbe053a1ecfe1706ebb28067a065342ef4459285b3d9b016361ec59d8691d82e04cb339e3c87b366f017196908432313b9700d3a45b28d2032ececa442a597676168d83e07026614932ca3d0f476172a00d943b01c094e163d5b0ca2940cc90e162d0a4296f23c530206d792018ec990840c96189ddd8653b34ca83181094a43b651b1a406d605c6c012127c1ff313d53)
(br 82
(k 7 13 0x104691dac96e54c0804540f0a83f62d85e056e05c94767a348ec4a0fd84a3b815b82e5266548bcc21285c7c5882172c9367a0b0b69c3d0b91e17621d8e9362a361688f8126cf5646b4082c548c7f36d847fa107a06153719)
(k 7 12 0xc9479241d00c7c7f0b02d421b9e0161b9e2f3c821198c51e0611806023f9ac1e161bd70e0b2151b0b42f762c85c1f90f330b4f23c8f60d2f169980d05de94dfc9f20540664bcdd86c790f5b164c92d953f0241a3f8bc54c903168162919206caf26e2c8042cb0805fc01882c347acf5a9c21ef2f00c465a0191f0229797d)))
(br 84
(br 82
(k 7 13 0x59330dfbd57230c80601c5a1417510b4240b231e81ff11b6c332dbd8bff844b1ac0b210302c242f4e82c8c21339e9cedb02dfd3fe08447022892c473a12abd8e7ab717ff7823108f9520ff85d890a0b88d440b01e03337b091d009812888fac8111adf1c510765e0b810bc3b6705ce8f6f4851279eaf8b016132a49a8802513d2b15)
(k 8 14 0x583a0ba307d260b5907f671a447c652b71fcf4b40c724161f0bab96c169995cb7ae16cacf23229836c5818da313b024b2364e9b48c45bc8af580493fdb57bae0e9640615c77f3f064660583a0ef58fc04543f908834a311980b7f05c665f7a2d9f818161e83da35fc918ca3d05d28172f330741617315702c2888cbd5c29498f40c29328f4659f1fc2c3a02570e018760ec365a1dab9288cb73381a08ae5916574150a4840c2147b488d4410818463110ab842312d0bfc2d1595c31036715ea201153d7d))
(br 174
(br 89
(k 7 12 0x13e8d0f405897ae1c4b0d9f9f49aae1d9520b69144f4ac28d482c764b02cf444129d84a364b0cf1e7ab2145651a0868c2f521834f1e210b0163f98c0876c73d9f23c8f198879c49dd7b03)
(br 149
(k 7 10 0xc5a57638d607dac0c255787006363595c8c4258c7a68672d01fa57b2363d642533ab94a2118a3c3167037d02e0b1b0b435c3cf9085a9f3111144112931c10a883fc07f9493e419c1fea225571440200b3be8ca1e6cf4a8f49952b)
(k 8 12 0xb801692119c6b4b13ece0b1b0233a27c026621dd204ae2bef690fe7d811582eae40b586ec097ab416364615c847d1b0c5ac0d04032b8722181638f24a86d5cfc358181b654082d5e1c570ce0452b74d0162d1b0b416420d94654ac24650587629c44572a0880c033495bf8af2f059a4ceae420adfcae4627dfc6757311521680b48293793e48206a06bcec195ec7fe1493e40c2d233385)))
(br 74
(k 8 12 0x1d9260f858182e3482a21035b510032f9f0fc0602348fc76349588c4b35a2c0c2d0401062027e1ee7c0d01034684b0190806623fc788c2e144f8081b1a0888c762da54ac2c359f7247d1f497bc2be78523b6d2b1ac812d9f4216b2549827cc59b46d0cf09dde819e81a4d8bc1da6ccc343a0207fc2c032043329010cc461b3e26c043a0195c2c108cc067c1db28f5261b7a0a9e4bd10229c1c9573f0043a0665e02778c869bead305b61ff0b2b09)
(br 64
(k 7 12 0x16d21f97a2b254c8670e97c9a040c3f018761fb490206b6a254a34173e97a7c4d0b4103ba90d4ca343288ea41a3c9fe7c0c53bf9342e14591f6344da68ac2c2cab81e17c99d6c4fb383dacfa067a268b33e109ac2b2b97926294d1d35c5b055fcae7e3f9b92663af5fe9ca74d0d09)
(br 184
(k 7 10 0x5a42d2058ec04465a5456c1f2d8b63b11858214db7042ce5a7a058b4690a82a76663106ff2d23850f13f3e97866234d0b4763f11bf82b919f9f7cd04691a71c0f2bd2a2a0541e665a1988d5cfc2d3702c5a1901a660a9181fc719e74d09)
(k 8 11 0x417f2b9f8032f7d00188f0727ac1e8796410864250a10864f40f1d341ef787651429047b921ee388858a69f4bc208265c091ee3bf86502d9cb67a134342464ac0f8f50a5e2c854061e9687aaf7a144462a3f9ac0945cb85eb6066e4286219951e56cbd573f16c821680cf5f41ee482d3d07aae1e96d3de857bd0b4af927ec70ecd228ad8628202fc6140b31fdcc77d3d2be9f3))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch127 : ClosedState 0 238 (0x10000000040084000010000000000000000000000, 0x10192491118410000000000000000000000000) :=
(br 144
(br 68
(k 8 12 0x2182c312a45c3a4c8ec3b310b11039e11b3854f16059f4c5643710ccae21c8d21e2caec58153722c861101b882a13e4e20672620181622539680154b382c5471590e2b36e367e108523d0a87237032ccf842330fc72b2198840c7c6b26842023a0e46c9e1ce58fc3d372d090f4d629e5ce4e238e797a7d3581672371532c3d4d0a4d929b84f5f44130b8ac918161d079017d1509a2f7d5901091cbd394e9e4d35d4efa1c75d92a73f2d35)
(br 84
(k 7 11 0x357f3f3ea1c0e9c59610c3c2a7e7d0102e1f3f3eac876351ca6f387e030e2f2cb1e4fc7f7d010e41f3f38df564231a8231fd9ca699613c8dc4711c9f96ef8d22182d740ea683b96123f83e394d3eac836390308c234d3e9c423cb2d97)
(br 156
(k 7 12 0xa16786e3f0d40d0b99a79f4bc1bc586c421f9abf81f0107c423d1ec12ba1a3203e3d25164a4d534370439eba1b85ae27e3f86e71791f73c294d0f4b4d77c38868711b81e7e1b420dc21710d7f67829354d0360f3f2db50dc117961a1e389f5657471168fa27f886e21e593597)
(k 8 11 0x58689914858881b395900f0116908cb27988062d2127c5a36720d8067203b2f7a1e52121bc5272358d6722a14ce5648c0a9c8298b0f16a16367e388d4490d45c2f86998c99e149b89e371f9a83b0b1a831d70c43b927ee3be188ec421d32c6e12278dce20eaf9acb80644725c46b0d8dc24012c835c2058fc436202c34023aba058820b08454041f8852c15692e852121a0fcfaba1f5935e779))))
(br 134
(br 152
(k 7 11 0xf80c38bf42285343f8717d8a681288fcfa348247c2e1f82c2e1f8ff39783a16959f42888cb42d17d9f8d2231ea791aa9278b42d97db03e9e1ed9a3fd53be97ee83e1d2f84a3494825a317047463b0e7787b969e0545cb11f1a4463a9a164d76f80b4853252c9dc07c9d392a27a0878caf6528d7c00d79e91be8a20fc087f6e9299b417793f61)
(k 7 12 0x1d0822a020786a584b87a596e2b1209f9e01ebe3f27869f4bf740b89aa11f5913455845914c045906f485306d88faca3eee8fa0d298a97bcb4829978af741f544177713d4d6429be8a82a56c201b9e9e009925e2ce7beb2c7799fc2b20687855347d2681eda532bb73d))
(br 141
(br 108
(k 7 13 0xd7961c848967a0d8e439091e8308d9ae5c42a6674621d6dcb679684be58d8dc7f38ad4f4ac32e141f5f3703f961087c250a72204e3960fa88161f091b03e0d5f6b02c921c61c04711f3d030a2ba1b264730a42b58a91638b481b6510f7a2b814e849441af863e5e29c7c340e87da68c0d4d5f2041d10a21999d6917c0b1c47e1e944b962fb2c0d87077c34a253d57)
(k 8 13 0x56cb010e434395910eb132cbcfe062d2cdf837e30fc6e1201c28fa37159ea1c1e86afee8363d3583d7f0a87a56021e8e56439328f4b5845f0587a0b2fd281f5f07cf4942e2bc727a1f68d7d3c7d2786e3f278487d6927c284f2f13cf55a821e93c3d9f87dd1f4174d275c231cb02451aa4772c518e996511713c9a3f3a5e42a2c648da8b2c510847397c6e21243ea2ca32cbf987278120ee5a68584d6d668e405f2d23b466b9626bd1c39347d7c0107c420f9c8187229b66bd2c3be102f5e3b513d6157))
(br 138
(br 108
(k 7 11 0x903e125b8b006b6cb0dc720f1695c2a12660dc721b87b2cb61a1a4770a432d0e4430f038f0038f37054067232e943b21b38b61fd75731012566586d81092d1165165a19022909571b)
(br 152
(k 7 10 0x12c0605c281796058484fc7c583141096630a05a7c24e118e5d0bc89f5b16cac9f42904014fbdd0e12667989f0e622d8a6824f848dee81f0905476038b22c414b0a90a760092c2a12661fd0c8e5b074fb471e1d83e962185e84c40fc9916cb28996511fd97886ce438593e0b091b61)
(k 7 11 0xc220645f62fdd10cb634a081a19865a49612188772de4008480f6410412f20495f48f20f12c7657976e1f4f32f0da764b0dbfac8328b0d8a81dcb05d440c0edeccb195903a1202288195b082a030361580c23d3ce0894d0f7fba12c06e2390ec061c8dd5f71e388e4111cb492c39038729801c09ce5bc80dbf808721b2d619f)))
(k 8 11 0x1685f571f194533e0743c0df043c7a5619c033e259947c6e9424ec4ca1d7927c3ac20acdc721b8adb7063c3cb747c65dbb74341c8f437040d9f191965e1ba1c9fba1ec743b1f6115e30878e83201165469e6103c36f63f260e604be15f74a67cccdd32c0d0979056dc008ab09520b0682a58855e409dd02c2a2b61019f03604b68a9163d2bc101a11d90ef96f20a87b1e5fc1375d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch139 : ClosedState 0 238 (0x10000000042004000010000000000000000000000, 0x10092491198410000000000000000000000000) :=
(br 140
(br 122
(br 144
(k 7 10 0x41d9a72464299dc3b8d059087a0082ca4c6141d2347c8d2980a5829310fe8e49009080216008b85b992665c99950df92bd29b58e8180b4915f1a578a42cbd19f24ec7c7b33c3bbd191d1b)
(k 8 12 0x36122346c068202c06420599c286914848623499c2882973a00c1b0185806028202e0219864740c1d8f8d848067a4f97a16018b71a0185908f601809880d4f008063c9d8599c2c393e490068226456d29b1485b953581848e803a94689e1dd4a343fe0ec37524f46cd8063b7b13c340916c3fe993c97aff3f0b1e04f4fa6c247c3a360b9242dbd8e829092080818010fa0a593e0b01fd00d6e1c4934d3952018082dfc843dc38d34e4fbf989367b068061b0b338553))
(br 87
(k 8 11 0x693508c12b30ecd2b335290d6d231c56766a13c1ecc7d03936b70f0faa6ae1f6dd32532b3d2509f3a10ca94c3edb842a67a084462b661f93cfa6f6398627a08def22a6a9614924238687433170902f4a21c5484173141254d627908fe323f988cecc0c2b1bc06497f1830e3f2fe55c2b018572a00d3c6e2b7f2b9080637856520581bf95cc41f8ada42b3b0ac9e2a6a1480c149d85215030d3385)
(br 147
(k 7 9 0x6c29663d2cc7a921062c1b35d98e88f9502cccb70a2a1054c258b0fc6e19a7d980fd0620fd472499cf45c06ce4521e0771e310d850f71e0d25ef6662d9186b3318e5eb6323a121488e0dc96380b853f0bc8f7f371fca63fb185b7f8f016fe12ccc384619612bc1)
(k 8 13 0x595c45acdbc1cb30cc542eb21645cbd1593cae123e4b06a46598d5921abc9052c15a6cd56636308c3820ac24bd5c3ca586ab304948688b59b048c1c740d8f5640e0d8f40f8e16c1cb3c36f03c761ea2c6c29984ec7aae1e9c3660e2e0c6560f824a1848c122dc686aaa30c6c92161daf45627dbcfcc119212155ec38de56119bc127e5eae0585b46925dc290bc102c54c7054adbc1c3b0ec2b290909e120b150d85))))
(br 144
(br 84
(k 6 9 0x1d35010184a290522ec3052fe02e20e0d4e25a0970c25174483a784a0e8080c03578f24a1e423d101290707429012d3702e022d0b40d406ec1f34076877e8c3ebf3f)
(br 156
(k 6 12 0xea5d5e290702515cf5f0543c9281f1709fe07e052a79c9012907049b8b20e968a26f578024a0ee25d977923587e4129441c2a6e2c8a26f07713f)
(br 68
(k 7 12 0x1c86c24350d404060083c38062d3cb890a048087a1b1c9c4b439031379e1bf25132e3938dc24100abfc413cb883a78af016c84af21123a1f8d0942c1c10808240ce500c132ed93c969b802170f83f1607c1c1703310b42d0b4043ef26a7e02e622125808e11b490148185988163700f3c84370a0048436091d11)
(k 7 12 0x22c1f1b0722a59230a40d9c8a44425578a45aabfce53c03129b838961bcca2cfc5e8d8dc0477dc4fc010a23a258b0066e71211c46c1c1f21cbe259b9c65c25808943bbe2f93d8cd4019b80ce488b88033715e591f1b0907ea20312806258b0a3925325fac033700dc48414e6c5222711b070943a1f02434b225b34252892c844b1f0135e779))))
(br 138
(br 108
(k 7 10 0x8c0635846692b878483301c370187c78e8b692a22d8030043da6c4390781eae920f6523a1fc6d811fc44a42c23493302cc4490585b27e9b56a5a4f81e39368e8fe16062580c07e8ff528d3d8e87b6949118f85)
(br 156
(k 4 6 0x14451145c435af324c9090f08e021f954b)
(br 84
(k 7 12 0x1e128022d51691d8151d0f92a02960524917510302318c2944042a3b01c02960b86b3101039f0b40efa8a4f228a489386de188d432258966a0fa8dd8087945928ec06129241f951170740c92dd82325a31443c540f0b6143a1f0957)
(k 7 12 0x144128510ad215259a82239c4b350104806233e0d4359f010881f512583a5212ae12c0611711c8bf4b3549812e716d0a1ff327e1c37d183b761f355707cee803258240185006254108e141d0f84eeabec86d511d80c4a849440343e5e026a960230b1e539f324da37854224284c582fb04ffa12f355779))))
(br 134
(br 172
(k 5 6 0x3883ac61286cdc5f01d3e245b8ac0461634b1851222585f4be3757)
(br 156
(k 4 6 0x82b2506d24f45f89052562d37)
(br 84
(k 7 12 0x1742874225a4523e0e81f1907f5d7c29129b829257da3570920ba247c3b0e0ba783e0b92be8383eb2128746e24a796849224a55c070ab883a4f8752cac348a55d7c589bc8ed235dec8e52fa1472489293701)
(k 7 13 0xb207001f78d29824ac27d0ea6567d570043aa73e93cb41b12a24de4d9bc578915c691213e462a89cf15cc85607a1b41eb158aa9856120d93cfa37539683e42b8925b8607e345a022595c5637090740743c24a78d1f8997012562d26d3e4f85404d11bd131a37a242c1c4f3eac80aa24692580fbcf958faa72d07c8894f03e51c3048027615b485696899f97bf))))
(br 141
(br 108
(k 7 12 0xb4de168d8160616956c40f4340d1c16ad928a20ff465b199ff5cb1e2880c5a428255da4430d81ca474168d2070a149e8081ffaf801ad87c580e010ac8f372d8503c01030d8370a7a018ac5a1686e5f61575149)
(k 8 13 0x848fb3e03834b2c607d864106d2694af1c8780249d707a92412557001e721cbf2e7207abe87890b4dd8c21cac5f63e97c984a20b783b1201048a66338d395e25373e93e01824061d5f7409478869f87136d91513c1cb22496b1df80e05257462d37124151d0f8e2449c41c061507c1f012b870123a1f4f02a3a1f00bec992e0fc983b5e3b02cc91f1a474014987094153b5f186de12c484a2a2880be8a228d795ee1078023ff25375761))
(br 137
(br 119
(k 7 10 0xaf02549ed1aee126a4b70115e354415abb7816a94683d2934904040cbf02de4c2074920b37c18f054309b8160a42c040f04cc15d6e520214bb83080abb796e8d510c6f6514f8049fc10331)
(br 159
(k 7 13 0x4f9f4c419e0a7cc67d5b0b8370c8cdb461214585a560ac2b2510c48522215e3b040c93609f46d24410fa42c212584821f584a40c040db486947e0ad8b7528c93cc129446a48931c22f31ac622634028203f54a158a88215a4c4b04a501611d1dc3d00506344f46806dc1b8ba242901611f)
(k 7 12 0x1f1f6249425224223a062341ff96e0e82cae54a60296378d83a4594c040d042b10867031b011a9813b8111944818e8194b0d8f8a60344b1c894f254dc5b2b83a67952b256301b304641fa1cb38823061c7d612901030fa2e5b16c921e07ed9c673056f0e3eb08096e611f253d)))
(k 6 10 0x390cc561e2382e0f03010dc4a818a4e41495ab85b1915cac16c995ccc3c7415c64573115a592aa23e1b8ac66254067214ab98c28170f0b4b70a0e5643b571f1b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch162 : ClosedState 0 238 (0x10000000040004080010000000000000000000000, 0x10092493198410000000000000000000000000) :=
(br 151
(br 129
(br 152
(k 7 10 0x13c024d08417d9a8071ff4b645f42f21689e19a72b52600948bec29db0a7643f29846190669f2cbf743498864a53483c8f04408a41c9333968a25f3bd020f232f0d4d21c8843e1c8791a6842470161)
(k 8 14 0x16311459230b749e425f9762961068c3ba560e0f32a6b3103cacfc3c8f32a62d21873c5b219c8dd13e4cc619721879185230adf3cbb1098e2bbf0fca9ac79134036e16935843cd42dc655210866c41c2206774f215db868357920862211191a31719a949a4058c0c40c2235951e479086065cdc168432f7e14b09020894bcb58796584652421f661b843071908101b49c9026e5b8a41cc44b838be6e5632c9a293923c1))
(br 108
(k 6 10 0xecaa7e4aae90a10a5bc9311586f2c334a4d28f31510700e4d1685b2a97807523ff850e497388383ff12abe580e435123)
(br 122
(k 5 10 0xfd6606b412d92a14fc0fba03acefc011441c0da096c941b85d3)
(br 150
(k 5 8 0x639500f2ccb1854428b0816c6560e659184d6133c9b6e6a1e4bf4d35b3)
(k 8 14 0x10c4269570943b1096c8cb443118682ab39a9a62385084860331af249075123502058a61ffd28d865042321d98aa350d4948611c66825b186148c3b1191aa20e7fd00f1a2e81c2c21017a682461aacdc63b25cd1500657d31442b07b79a8d2e332d6635a3250b379076ce0b615b9aa18c6350430acc58e542b3500f2eec35155d042c20859c216151192622b052a20321016b71ff8da099238e54a2cb2df246456146dc06420ffc6d8c49876cfba28bc816c220856dcd41c699aacc34d188486c610b080feb341c4247412301)))))
(br 145
(br 108
(k 7 12 0x8502d5180ea63c62288050cfc5b218ae152b4b4a90385230061bcb0958c71d48c6141356cee03308c9c71e5498a8838388446654be54c29521b8ad8ca35f8b5d2c52a0dd1d2aa24ab78221515ae8222b05c62ae522d95c2baf93fc7f6691d4a7191cff1e38dbc66742543ff1e2e8b6e30ff8ca96040ac5c6446521e0572e95d3078b695390be6232c5c645f23570309)
(br 140
(br 122
(k 7 10 0x1441b288954c2542842a23784a21519d1440f09930242fa4191481217b614a425b5100433510cc9504950955393030339937ce878665212274621dd333b1f530a5e2140b250fd8215112ce809190084a015329b3)
(k 7 12 0xae0781c4227c2832510bc8c857b144b785551042e8411a7984aa0d5742f34541ec0c848b0acd5745107170290d790a4acae4292aba2a1682f0d0ccb4bd63a6ce92a1699c9856521e04ff0b1864ef4a90c846192f27829230ca6e380f292b030902e423eb086e3f15b18622300c2b2921410177a7d1fd981594908162b5d3501e52470161519054c4292b5d0901))
(br 156
(k 7 11 0xa81b43013f02e1a150c53a5f0ae2c2bcb036cc05745100c6d518911219032a5445c3686c42a232ce2436600cc4510186e7967948c86c1486dfcad8c041c37196f2ba368a98e31d75b40c372b09)
(br 84
(k 7 10 0x240c4485838658ac2cbf0e1fbf80801169bebf4d67004bf0577d342c388fed7e03cb97d9882850072c155f05c0216059120129352240314808389523879bc0b2f8181707958170fbd29095705107018b84a511429a06285355e24079a882512300c0e5d3115c1e0303d44840426e397c7e284fcbe0f9150c95e87ab8ba2a079688e1f174cc2e5b030993)
(br 76
(k 6 9 0x24030487e09111902423523397c6b3f80e0979a70100602063e602f211044aa08a78f2110117d8be01844330f092f932240200838026a24c5e1e498197a2b290957)
(k 8 12 0x2bcafcd150160f1200c65520b170071b0b094ba038dd487705d98160e3f19110ba3221084ba6a020a6a4174f0587259ae852c9571905719170ba1a03338b0ba290d17404d42417fa45e121f97c5f0cc24be4cc6024642ee48599e355f25c137a3f05c0b1171b3a100e1603846a41ab88a41609010fa5e0386c15449c8d5345a2be0400ca9488835092241c09030cc6b311088cb9961486216223440422e2f366168441117d81208e59786a26b2d7a11097993bf))))))
(br 157
(k 8 15 0x2b85f2f9300c0ff86b33677e09e8757268048ca33f08ca20e0fcbecc02cbeae174360dbfa6c9918ae7e0a726465107072bf2fb307cb086b3f038460d83ab87e0f6c29a268370e02472619866e36b02d840b56dfd9ec87e048ec07ee3492a20e04ad6af8107ecbf66f21b80c03d784ad617c9a6a1f676e00836aa2480feb8c3fe4919c6a88954711c661e1224d5aa2498795a30c98d9196e060bc8cee035dd3)
(k 6 10 0x1b013f01e1366005baae46118ae120600e2c6a1b0529309448576717a4c07740b0b8249301bf08c134a43fea205a6652120192636065fc63bf290124e258409448062901b707))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch177 : ClosedState 0 238 (0x10000000040004000010000000000000000000000, 0x10092493198490000000000000000000000000) :=
(br 109
(br 157
(br 140
(k 7 15 0x6c1c4601c1e462c88c6d24210c44223470852a10b580818464b198c2198d4b51c3b8ed9d5a3d5b91e351985a4846dd19b351a2a8051acead1eadcff20ad5a763ba6674168131ede5416c0846163608654b6070a019455a289de743ea8c98fa1a8fe5361f9f546dc4e8d6a4674f4f8216719b0c08358d248fece1f92a561e3021a2f87330b5d)
(br 156
(k 6 11 0x12a126a0ac041c5f3e93512371f4af1f43d36cc9522c6b5e1aa2dacfc950a0302c7e6907eb20aea416190d635d)
(br 172
(k 6 13 0x1bc2c1c0791d2a1b09154164987e7115864531b0b01074b234951d96627fb7858d61417eccd42bc095e6b930d5c4fc94061b816c25f03261675686a16c6935d)
(br 180
(k 7 11 0xf24c6d240f02d34942b85c290a0f35966360a6370ec706cae4c048c9306c2c210586193058da48de230c2de170a0e0388c2564c052c01031ac6b06d5d9c1622dad5e9593253f0446e0582b95673f18e72309bcf81606918954b3f935d)
(k 8 11 0x17e835a1159ff9c850fc955c19cff443f9fcdb187d2f930723fd10fe110b388f66c0d9f83d2b1fcfcd67c4d568164b08d330a030fd82510c1f93f1b0950b5f02134d4f6cc1117c9df80123039742f9c48c940759d7838b78388500b891974e4388186351ab86c94ba7e0667f4d3e918fa0e5799296248a602365d3f931240d9f92a14391f98c2b1f9f64d7437856961b0706616460ac1c232501902c738816a6367e023fb61)))))
(br 151
(br 85
(k 8 15 0x3f699683e5d468385d5907c1f1c5901805e68f83b785b6a2cd6406470c20b0715cd6061c86c3f6b2bac8f8480602d856e5b9847c1e24191687c44b31f8d42f4f838670711ec83e348d47a9307efecec60f45eff3fba01d3ece2f00f9a250b02e4efc1b598d60acae12367e1e9189318c5ffcb1f8566e870ff8bc636703fa330b07610fc6a2fd8c1edc2b8d82bce9480d2a1b0700e1c033719c5e9e11d301)
(br 166
(k 7 12 0x2e9261b0c8120121070e45e711ea4cbe46048be4f013504f80959aacefc239181c05197932b071180825d2a560f26b32b848561272e560f12c2598560e26856026b6e128427d26d371c11f5847764d0853c1aa6e38082d2111d3)
(br 76
(k 8 13 0x7e8ed241cba1281207011b0ba57089fb4c5d27c089480839584a038085a9f091b33011d32554822169856e0307010290d8083849083e01ae81f0112463012b024026e1127838068f84807630bc7c0463113f1901c090d094b41faddce27dbc9f3b6717b941c864f8b4940f17c5f0ffcaa3481470d91a168d9484809a81a2d07f0c5716da824078906da63d0c30f262f0123)
(br 175
(k 8 14 0x5a070bab207c72eed401ae8d4463083c487eb35fb4c44108d4363e12084941a8f9ac42058846c240dc98bc1c1e88584c7d323010421b03b78460789048ba24c1cac36210123621a10242510809abc8112b1087e36499189701350021211b3bf0b5120907a1b2301610367e1684a026b6e12b1c1b638084223a6cf906e49839580e3602c020e42049a81b118d6cefc06c1c2123014481b010f84b087e169adb84a1086c0423a62ff)
(k 6 9 0x7e0c838ae390398e090f2301d120f8487e17f4290bfcac1c3d1091c3e4602c21f81c56168acd6dc251088d8e1a80e0f5db1c8c042111d3)))))
(br 154
(br 76
(k 7 11 0x49071181090252020e2301c46091f1b0c4511d908fc6a2b91c29120046cfc2d2b91928124f8242389590643422ba2d80415b18033f4a0084412420047c0163224133e62024223e011903)
(br 85
(k 7 11 0x1665901ae80601ab9f8b2461e82c1b2880d9c51428043e520e0246c07850d49459024a20eba1765c09573881bc8231b1e8022e84ac90a0a4a212ba0e1288817973882201631fe7c0efc34975645a2e83829072e81db8ae0708c010724c246c0902e1487fc1c3d23010308c9438452120ba88383309595d61)
(br 175
(k 8 13 0x35d1f8639482c64420e4b95c8cb30883b288380b072c9180e5efc092cc7eba14574360e01c12322103790fc2b92802360d9c40c8cbac20482b0d2cae80edc3f06c420e3684b2e461181c060484766fcb31f8032b1086c1c6af2021011b070d61b252302512bac2048090d2cae80edcbfa1680107570660391d98d144838921f0091b0cb90a250441fc9441d7403824644206f212974076e2ff)
(k 7 13 0x3629070950a4608ae84a038246c062fa4c16ba42894061981faba7f90d5269204974060380c84560383e12360d9af3bc8ba01da80e2e0f84892252e88df80e01c046c0091929120f848181f0584a2575841a9281e511541cb2ba03b7094115d01cbb6e02e520e0deae464a08c1751075d619d))))
(br 76
(k 7 13 0xe03155522d27da84a1181c48031f090b43e1744a32c62208ca417c87e23290b56e3f1ff1c611fadcbfae0fd6e0e2307f8561116f7a48d833d31a88c5b8bccc627f0a1fa7c5a4a108bc31988659d6e5f0301)
(k 8 13 0x5d00d1c08cc8061e0ba8a4a1428b4c442e01848f8be128123603e709407358180e3f119246d840301c6edc0401094440f45e030a252e97f485129742912974bfac22e8b4b22e838aede7471158452e0182b5d0931c56020d80c4a23a601974032ec483e5d090fe9a2b9c4570e5f016100cba2e9980e032100c6459038d801d32bb7ef044615b8ff26694808039480a889e088247c1fb081483b38d6177eb70d6ce0b9782f4c040c69888669f1680928de0e59c3e065f88ae80f978d6a967018531)))))
(br 131
(k 7 12 0x160324c243d8182c93093102454428186a16066177a3c8bc9e1aa6e38dc292b09d310ab3010ac242b9d2ccc62bef02b016304a14543dd98870163006030a22e4c4a809d8a424c6dc0ccaa2c7a12ec43e13825b8232a00c5b2c7a350036e03850a496474289e110c61c04b103fa357b1f27c324f3309dd)
(k 8 14 0x2956e027b2134d640f0ee547a122c80f6ec110cb3ba02c848659ef164c113c33ba123e0622f85ca8f4231ea896e0bcd21162c6b20b7756e861987c218f7756f9a0f7756e8e12029614455ba471ec7c5f598083eb22383f63014303c860e50d2a0f4724c95391f0903044120fc0412620480c541b95c240321052123f31054015735dd0024200824c6dc350cc220a4cc069c478cc24221980d88022dc06024235dd2dfbc0314852222dc12520301312545a56bbadc2b0315d385)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch195 : ClosedState 0 238 (0x1400000040004000010000000000000000000000, 0x10010010491118410000000000000000000000000) :=
(br 115
(br 92
(k 7 12 0x5b1509cc4b209f043a86014d61a029d86b0b2c939660513a1f480859cb66e261b5ad323b272cc3b270161567375d2bd366ade0ceb25a7197c66ad8d024be023cec435048ad4a38160d18b9c078dc376b0935d526be66b9fd9c5583fe1ea35b0dc262706566ba2a59cb60be25e00f9d35af0540d0987cd81e810344c0659050273aef18840f6959025b6d273b3d)
(br 108
(k 6 8 0x643d0c8cc0d211305b069e9583e0b0f435b49c1e9587ada7e10c7a023c832564b8db4e5e1a25cbc3f1eef8da97a72d35)
(br 144
(k 7 13 0x30ab69ac07ca5c3e4c790743d741703d04053593a1eb23583f90f15097930f358dc0e87aec58690a424173b0d0ecb470a18183be113ac81206c98ab69988605e4c860503012da2a3883c498f83cbade3f01f2e5e1f85ff3f9787f42da1a320dc0a060fac9beb50d076ba052d3100c1d011fcf21a28976770f2d21)
(k 8 12 0x1ec4e1e9a44e1087a273528464272b4d07a6ab215894f2134562fd3cf08c43b27031709c3518ac80a272b384621d8f49c0c7c271f8423502a4e569a188840405078840c743887a04350300c0a561f815e433108f26a3a16ccc422a4f25e6a098d2052f1f8f464543d0f23221690287a6bde0187a7e3d829883218942322f8c4a119796d03201bb1dcd6f26a12aed368cf892a6b792b270d))))
(br 109
(br 144
(k 8 11 0x4a37218060e70bbc3aba13a14ba2e9764e0e0e894090eaec595a00d3801a77929cbc150397615272ea68ba5ada66038df5380bc803012c82e1f07a10d62a5393c1cbc0183974b4c45517ec15a318c5fb18c3fce0213974852e8bec5fb0d01e1f0105c3e0e4284e3e70ae86d082ff93db4138380e5cbc07827bb079701c2b263785c070750c55b534640480807010543684070684737d380bc8515d2d21)
(br 128
(br 82
(k 6 8 0xe177854344c0d691ec150d0e838957716f8407eac04d40243cd65600b6998a179285b40f971927)
(k 8 13 0x701c8407838c8320389ccc0d436d0ee0f97350741383e941c130d49c27148386a1e025909c341384e1e022e81e2ab893839645d1386d08270d084271907f1d101c3f1383e5d0e89c1ccc138a8ba21c049c1cc4131280e15273504e1e150a4ba0f93838c978012c8ba1ad2009645d0d3f064951b5ac1e020022a6a1a4e076544b8d00415194903d74179889901350c9383bc8252e9f83d0d1de7a022601d7780dda59324bdd87f2ba14b74bb4af78f5494c8a43f9150e898385f0dbc2321a078f46be101272b))
(k 7 10 0x1740e1541cc4008390807a30694e02320046423432034e2fb3504e022e89c342139c641fc4d11b84e070fc8ba518346b0107190649ee55f80719ab6d00f329b00ebcd5e45d00c26008390815130dad67e27331741ecc939886f5d856ac0ff53efc6480b477c1700627814b80d39a96813139e8190d5d064d4812a94a320e12fe30e19012b)))
(br 139
(br 92
(k 8 14 0x10c21bc8ac14a1878523d9d83843291d81455541ee195564249423ef60ec0abb9a03f4aa0b0fc52058d4301e854ef0c0ab51902a523b02aa99a170a0521e3dc32341564510a2da0e2eca43c6e379e4e15d8164f90f03cac1424343b0ba16038d554551210c2a315501cd6691545476160a15426d6072b41e0a9e41eda878205574d62a8386b0aa041ef663102d60f34903aece86021e4560a13f28621bd8543c310adec26156b102f20f4b8de0cbbe39b8155d3598e29436d091d)
(br 162
(k 7 10 0x161e83a143b039745c268ee0f4a19552c8de0fa15b52a6b2d42e01384141b7842419559360f88120a81e544297795b25f6b24d82daf21a02802096b002d626005ada40485c3c176b771d)
(br 134
(k 7 11 0x5c8655150ec860672a148602b0476aa0e591fc3c8ad18e26b0780e389b53a2afe2ecaa2a071c455bb6b79011680e154d1d12bde0e8a5b4e237204813b8b2550f971027a2f30557bc2a8be4dc4296dbb28807febb4080a180166a8455564c43c1790d)
(br 85
(k 7 13 0xa5d35a645d31d0db43735a64556da33c4aa1330ebf55518aa6d4c80bc8aafe56afd320b8b62a35e0b6978383f83ec14b69c4bc1c0cc12d0de0200c28de37091ac520ebb9441c3b0280a6e2add80aa22a5918c7e3b1dbbe17e98c141710c041326f22ca14712c876f2bb321af040b49bf8291dd98d60f4250b04bcc1638126b005322b26359f81d5d3b796d0d)
(k 7 12 0xe150b1d0170a1a172c817152181707f83964a33f98221848bb13e4240c2a5e21a68e8fe4693c17e22f02cf24d178bec668089e597f17d58124305966843ca1e086b68aa2e8bb79137b49d3738a5c1c742341d7403e88bcf30a1a0862e5515018291db05541c3f8bc9a2a1fc1f6551c5825e0e3a3c8bc9a09086fe5fb0bc9b5621d087a43c10d6d19)))))
(br 103
(br 151
(k 8 12 0x350786938abcaf0ecc6ed7464ca9c421189cc0c83ec7ec7760e0938d24dd83892b30f430101eba399e4d426b983c486314eed5e0f1cd0c1583ec432f2acb8e6e20e04cec2b3c838f2866b82198a63b0b01b2e531d9892fea3c8a50c0396dcc6a1afa89b73324d42cee0e71a290759a187848420246a21790d05579269a884620e2d02c0255024430204954862199212161e10d5e0493e43f2711abcb980e02404aa2a804ecc4690ba3ff3b0b2b05)
(k 7 11 0x2141302831010caebc8b44c8c90a252e988bada211504a6631b0464609282e015d31154841c31108188085e54e222d5e0217975d002c107f982172f07030a203070026e05002f2156b130179a3c59c05743c9b86f2ebc8284b9803006bc632db69832e0e17405ac530346f01630935e8197052b))
(k 8 14 0x8504974cc42975e45d0319174842eb6892323c90ce8850981464132113626052eb988504974cc42975e464052b17412e60980c8786c403974cc490197464790380c841083a4c73108289567d90c2b975db1ef05549238284c2a8bdce1421002c632735d15174561599812852e8c89e018c826032ebd851669edbc8e3d01211eeaaa92145d0f848c97dcf743d03863b10273414070323805091f0141215552013fce691c070a0058ca92a807340b2a843af4d814790be4ec061c379987ca1017b5d31)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch211 : ClosedState 0 238 (0x500000040084000010000000000000000000000, 0x11010010491118410000000000000000000000000) :=
(br 92
(k 7 13 0x22d36af09371d4b21e0488c346756a18ea7f17d5a8604d7c37a40a875a4852f9193629350426e0f02c344dbc230a4241516805522616b38d267ad08d7d1c131a82c472d10c350d08d1f047f013d0091507a6a62b1f347847d7799fd9ce70347fa0343fea9f30143dc10febaf83e19d0c6e0fc1f12f)
(br 108
(br 97
(k 6 11 0x98131ec3918093d8721f1ec39187a211310c125b1e9fd28333f098785187e1c8da40b00ca42151899e619c38d6148fd3978779d6895f7a9b3d35)
(k 8 12 0x210b0fc541f8bf8c199fdeba8427a1880b4a579a5bc231a86a627a03b466a1e81694fc1307b4a673f085a54c529783aaf6f028b10a87424bd528cdd4fc0f9a884f43dec1e808c20929cd4c4189f8026a1a9a48c2c1fbc9ac750c2d0e87c3c81fa76d350f74646de118d4a30fd283a1f331b4091f51ab4c4bcdc1089843330f4c4fc69098f4d49d2a7843d17f7854629f0e85ea31f2347))
(br 84
(br 90
(k 6 9 0x19c660fe625f46047ae5eab472d11c423a2c934930544e8c70bdb0c23a3189e87502d2a3c6601fb463d312f1714646350fc0b4a1ae5ef666211f)
(br 83
(k 7 11 0x5a66099093e518b9187a0538c8c130290c7a169197f7849f08c5c112def025521085489908f5fd0f3e1fb104c21d904de41b118867c3f0288ca554898b8a8175488cbc548985e4746011d)
(k 8 13 0x1a40fd79184c5b0f8262e0f829780a5b0b83b467e008e33100968262e52884623e7a38c3fca099bc5e3d4d03e1da5128331f0eb49422f0e0844c050844fa4059184dbc230cc62ea052f04621188284231753d2944a67054622e7efea6478cc1b198d7bc1f05d88161f8b8a8023a1a9c6ea050986a130cdd40a5e1a84dbc051a9d4f4e93c9fbd91e1f9987a42098fc7bc21d48b05a504cea66749bc7a4235ef04c5e09b78f47e2a1687c1762028fc75fc3c0a5bc7e3d1796823e10147e2a311719c332f1d43)))
(br 172
(k 8 15 0x1dcd22c904242f7527cad2f008a83e17014ea3feb1d26f1d40a5e3f27c85fc6011d0147e2b160e87c0a20ba8246c131d40a1fd4c1ef513e904dbc8e420261f99b02e1f90f979a85e4eb8405098a9682a8b3688434750284c4f351d06c1f4d8843a124c82a1d0969074d40a0343a42261f903ad20508fc641751b4422623562980c263a81427d20846b260484e6472de00813099f4706269098d64c352505c3e0f98ba8628b052f02b163505c150d313fa1)
(br 180
(k 7 13 0x985c09d8a9c2a1a098e8ce3d0cc42262387c15528685c8c449d0a85c13548263d012786da86f39148e29707c4f23cca5c944f05c9e175e07c174a170f53ce48c06f49d6e1189e81a8e0a4f86b2310858993e1e85ba84f0d3fa1)
(k 7 12 0x46022d0cc461a118f85c3a3f83e1d0bbd90c1a09a783a433f83a1a5fbe9047c21a88d4a5fd05a012c998d21685c4c846a0997c8e9c1f0b80a133a88e7c5b623495217358988c751c171a8120f918d51f216834031184c0a2e4d8940a3e3a824463b4a2c43b5a0f835c21dd7045fcd74f03ef66701426755ba7332f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch220 : ClosedState 0 238 (0x500000040004000010000000000000000000000, 0x11010010491198410000000000000000000000000) :=
(br 103
(br 108
(k 8 12 0x6a1ad62616c4c4a460685b13dd0716c1e1f0645e6e03ec46314716d9a18b3ab4312909ee84853067644c131abc9850c0065f0a2b45f464a46094bcaa0e078960f471160a1a9b5321ede11e040c241f35946974d9a8ce7b731ec4cb780c347b0345eb7ba3226d24e8d61f81006ce2f69006cfb21303403637106d6c8c89862178cb893f4ad3389651028d21f3a03ca32a4912c08e61913bd013b166ca8271a4906219372518c2631b881f18ce3da1c0367810ac323511ce80d178c89866311194e2f1971dd75)
(br 92
(k 7 10 0x136902c51750985109bae68a8f6018c8f6aa335fc3e160a0588f5a259440b1787805696f9d0065e00c2ef41917ee81e4715ed2de03e38107d5a11fd4966fcd13374a424430426967130859a690901)
(br 84
(k 8 12 0x116862109426d23a81c461302c2669cd1501f63f528231284c1fe09b7a692611da4194113a30a2ea288384c4a1291c69cd232f1705a4d144465eea0990828297f01e1f1081d887f672d01fe3483e33416f4d11c1e239c86e6bbd9fc7c3323e5bb9a5e120483621130a4061b070848e4628c1c0752a1809b7bf91c84432384a582e63026fe4210c42de2fcd126136f17d182113476901)
(br 76
(k 7 13 0x988cd21d4461399065fdb27901c7e1311b64f39a2a33695620c868bc0c5d59cb4140a465fd625584c52ad0d0663910b359c261094ab4b466d399a1f4f2f0929c0f0328209cd07e0e4363334ce42fe20a38262f334f74e0981cd2cf466893c02c984c5f70e02008de32056791909052342118d48f2d900dc465d41b156ce7b210f2123b8242b035b191311)
(br 60
(k 7 12 0x11ccf91ff3417918d43d81998647fa024645c0924cfe3fd0519c820904c468d1a4473210b34243f202025a42b0c884146912c8432262204c542e03842260210828932f8786619390bcbe13cd108484a350041c1700898428d05014261b5bda4243f2025a40a12c8436191311790140109013c6ea11d9)
(k 7 10 0x542e108286a21090fee5211a808261502826026f1bc246419867355a5e2cc541317234160a1bc64cd8b26cd44212024649b35024840415048ea0f8484c64073a8144b1605f34171f568d9787e43a84c5f61bda427d24dba49b74898696f091911))))))
(br 109
(br 76
(br 122
(k 5 7 0x2880c4a1b2063e32ea4b8343e0fba90a1f3914d2e632523)
(k 8 13 0x306c42331311e8da814838327e234b0992907118d8421fe6a343d490d82b4db641ca44c148187a250946c19033f06c5e129e91846118846c4f44040300c1f2790364a433f06c2d0b41f279350c61f011909fcda32843cd3b186404844c04c041a04c049e0deb7a83e4253d66c4f39e90251301d9236f01c461441c470a0f4631b3f119280cce80f35198667c1f20dbc83619d913150423647176d9072911c0c350c94636210a53e0d331311a474b1bc4c210301e13010ce8c4f2f1b1f09))
(br 84
(k 8 15 0x128661f24898b8060388c6c17c9fc0183c521b8763130104aea0d91888331301e363e12048091180a592a490c60f3305c64a44c11808772311250523e491bc3300949244c6f08c443b918b928bfe742585307118d84c431e87c42de038662113d1010060e230a44a1ec04844c5c129188f080384f440411818464a345ec9e262e03c4c3e47090061992ba89629929188f78866318c6e430318c097b1b8f822118b92988460707a633f0048c946303cc6321c91946631b1315)
(br 172
(k 8 14 0x26170d53ade096bc540d8091c241304c4a2e0844dbc07098a81b1f01e363790898487e4751104c031713a26de0384c54518844c240a928d4510705c9b4c885bc2a2606c7c1b06e6c4226121f91d446ac130362625018b8443f09b78238f8d80c6f0d898480d898945c220183e36121a421136f04c4a2e1100c331309a707f8d207098a20789b690a251bc1e26323481c09378990817094bddcd674210d84c131280c5c1b0fcd413216f08f086f0f91d2c048f8da1417251bc1206622646a3f250646a1b1315a1)
(k 8 16 0x388c048d03f1a2d010345b6a26128a677168980c5c291080c1b084051a331311c36031f09006ea2f91888092fe8de09a7024262a07c4a462201c263fd104dbc2200c360a4360227a2bb08826120392d0a4a8a44c11259d0523fd108f097f40885cde92118fc040b9bc8c030d848f8173f119280feec645c2909064365190b789d380e11c28a3009f92852394c898a8850f91c1725232143e0e4282e0b013f31a1d9))))
(br 133
(br 76
(k 7 11 0x1204c6869541685a2642334528d0bc5a360aaace04c2305090b4c69f0240c843388822ad3182ac8730d848547311a1c15551c1e9082ab206c5582398b41555243da3415823088819031ecb601b382ac8730560aa8e6029447313b112c271a189cd1c779e464e61e90818bd4b806f219a9c984c6c247c0cc32220391c7a2a1ee0a486219551462f188f2d919111f25)
(br 123
(k 7 12 0x887a4fd9c7a228463c622288c6260f5559c576431d093a314fd93a310fc82191c3ece4f922c3231e3110166a0584d8c433586d9c55e40b0f8c41f27e807d91c7a920b05fd330c8f83e63c607bc6923384c1e162a79b8c230cce80fe309f781b0f38d44a971898a9c60f97988bb0886309b866b16316cf6528cd8c09ad878f5244d55064621b979ca230dc646631a31fc1)
(br 95
(k 7 12 0x6c423309043c6220846619a1d9012323508812211a80b01829d25517848cd0bc800dfc8fc6420a17bef1eec484141e91c3d23d8908493a0184fbc5d840d0348c66024c637172a8c9620f634f61a43821ecce0a2ae08479d01b5b6212e63b80c161784817b273052030dc105cc6376131)
(k 8 12 0x3163591525a42024a40bb10d83d3198818b99a0de563431290daa829018692a0314af429e3171ec3221084efcd3bc2a52030d8b9621b556713e420f48433090d8d1329d62632c67c3984868b1090aaa8f2798462ac22e31942119f0a431115914e07d8bbc62121a3c985de31170302e462a8ceb3b21546de4c22b554ad5973054700af20bb09cc21c10142e0c91a43834e05f04611878c441700c8416c4b56885c0bb088842308b8e6aa0a04c5cab83de1198256b9aa816592a8d8c1308b9827355131549))))
(k 7 13 0x32380a0900c1f66f238850102826ac108184d0a0902d0bc893820882409051bc850984812048ca2c420af2048120ae60240c0a0489e0d883984a38e60a4a89332738515182026087c2160808188e0a019ce14c459154b292438086f1f238481f0c51c2414193da1c6f16d1c8402d88e68e12263b82439cd8844e14108082413c103dd))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch236 : ClosedState 0 238 (0x401000040004000110000000000000000000000, 0x11110010491118410000000000000000000000000) :=
(br 103
(br 170
(k 4 7 0x110640f551c6ea160a0cc49140701)
(br 163
(k 5 8 0x461dd12160d03c2aaa4e4503c072243e5c0a1382a8e7b6b09)
(k 8 14 0x1449ca19178884ed91525c3cdf268643fd7985faef21ed13e6289ecb421eb8087bdf196703c0a8915fb205bc8a8441525c3c26b43df19e67b67012225e3d80c465695bc61232668240504f18125eaa12d5ec97086c14228900d1213ecb84242f450b08e7b090586b0909d0d9c3d849780c085a1928c0f8d054125a048cd687bdf1ae3c4ddb1ec2ffd180e0507c6f99cef30de6607ded8ded9709dcd3be321604814770cc246402228045d1ec3c24bfe144f63fd027c409d7112f1ec5ef33cc2c46bc77d5602139ec8d4319679d)))
(k 8 12 0x10a5db1214ba622c8720514aa81e1c40f2955e314a0f550cd68c3028c8b2438d5f0ba85c30a4242c8243c14bc330f21f1a850b0d27047055905ace4217c5fae718785ea94724816ba1a10c0e2d413c61e4e03f0c518903ed5742f5485a09ad0541e1e6b49e342749055501eaa8902c14050189c247dd438f197cce138be0284e1e161a02c9cb7a42f99c64020c59cb44d8e4ea1c87fec467310e49c2dbc2d01face5f47063ae1fe8bfe079740a1a1f2f45))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch240 : ClosedState 0 238 (0x401000040004000011000000000000000000000, 0x11110010491118410100000000000000000000000) :=
(br 103
(k 7 11 0x20a52636c483fc1b448366b02b38a526de9a1097ece5a408391506c3e4c03ca83fd333cd6c2ffa1b684797fc3fd6d00a06010a80a01071b01c8c7f601c8647ce8861b8138b6bc82302846125a008148109031444a0902a24022307972f)
(br 115
(k 8 12 0x1ac5e8c5447590e2de062c87f461f80bc81605854044706c1e0c4a5b4fd64369f836716f037f08f93170931c8a8b87dbd341388c623e388e10aa2dfe4c5c670eca4218ec8c39270b2c44f26de01513b68bbfb8cce8e222783c17008c42938b78fc50b68841fda5c8d1f8c7f198760edec8433396f1f8121b10a3b3968311eccc7c0a80a3623a509cb2138183fb2850eda2a663842a1d93b6c78fe3b1c43605030a988b8148d80a463fb0ba523f1444676da198c4389d862520523972d2f)
(br 109
(k 7 13 0xa300819eb83e320200cc44e15a3a1164494999d1209070a80e0386c2cce084bff2602fe08d1c021399b8c1b05212bace5a0f82e1f2906c2ace03ecde16138564d34170f8217f470941192b888e490f94f182a3f98b3862e509c64271704e6f19728fc98921399819e11383ec252e83d8f8c8d60f33276f0b110664e08ae86616118c40892998b807231987f11311f2f)
(k 6 11 0x205db4464a11a1816b207c434602ac80bd18182e0e0facd080f908ce2e061083e49338b8380ab2fe0941c31030c47cbc330552419670fa68029888c5c67212d75))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch244 : ClosedState 0 238 (0x10000401000040004000010000000000000000000000, 0x11110010491118410101000000000000000000000) :=
(br 176
(br 52
(k 8 12 0x240e43030fe1401c982d74172a9648624ce39a38818813f430d27174251b06c4a0300c864f0206c8642251f87ec2883974d6439d116ba07ec9c05824ccd63606c050e4c5d01806273b044941708c9b8a086b250ba432f4085e2771174d643178ba436f0b3b00c860b90e1a5e0a89c0b3b00c3486de04a351e4c4ac9916ba1682d0cfd148908a039303803935d0fe86205c78bb0b197f00c0e5d176ed126645b58330b4305a0317176242d457175)
(br 60
(k 7 13 0x3a451143a270fc84e5d0549674253a8467c750949ebc750549449a0884045f5908ad206d04b24e06904b2ba0e838ba4575a5992245d12874440741cb33212966bc07445c4ec9c38c4ba821c986875163457a7c54410104f262e10e4d140c75074ea139143a752f9d1d43b023a81a4e1ec2a1a8a708ec98480133479d67f193f)
(k 7 13 0x99849b48a842430101e2493091d1744e0380c4e498c46c27bb010b4062e01b78360709c991b931505aba0324c6c2504019bc12d21649eec168bb8825138397625d45f07643019300c2721ac8b7a45916a381601018b5bc43d28fe621d4860609169997926433f45)))
(br 155
(k 7 11 0x2a82a4c892049c1202c249707210160e0aa041613360b82c940f8483e1889c2c44048f82c27490110299012649499491593410ee5f05821c09782c266c0a03c4e3b8251ca73e1889c7e4d147729a345a2a8b6b4070b02c02058041e04951b80e1f94baf8220110c9e0ee228c9a2a0863416222980e218d01931d)
(br 169
(k 7 10 0x2ea080a5d751ac0a8a03a04110387ec745d175040fd8e8be8a6e2efac052083fc02ba9048a623b80b025f1d1048a3b8e8ccb81f05d75d4310aa092a0f758c42a8a4a83f2970c4118f1fc9dc764c2e8ba62820280a0ff1744a62ea748ba5e174bcc51419887a411190bc5a118f0f64327f485a118fbf0140211ab1d71)
(br 113
(k 7 11 0xc0e5d0ee1216803933880b48e82d0fa892c37f19c41421814e3c60601564170316aeba82e80ddcdc5d0052c435101d78022e825dc5dbb44802861e075bc4a5d6b12ca2252e80dc5042fcb59c6f0b3a41d9d78d1dc44a90d2e1e06b58024c9dc761a03719345)
(br 183
(br 78
(k 7 12 0xbdaf4a8251381cbb5e2eca9760a379767707f8779d01c3f7be630f0fc84e5d0281f609c3c2706ae81c0a5f2e2ec5404a281ebb75eb08a1d770fc9b85d0d0ba2711413a82ea09d7ac75208743f20ff01c050397434b27f00e690d1d89c47a43a81abbd60e87e4bc0d10a5d0d0e978821d11ab02e8a75076034fc925045f08275eb030da171)
(k 7 11 0x56bc3b01f617c3cbc9c5d03ec0702974bc342f86874828f2e027348587ae88a0a3a9043a0e1f911477753702e592705c74690bd651442939740e82019641a0f85c1a5eeae24a95e950fca5c45371d4751da2905c40287e52e004748a6e0b8743b4a8dd14074171bf31))
(k 6 10 0x3b10ebd2e9307c965142975a43b02a5c95389ae4d1435c98fc110ad7a095a06d180b9a068b574c61f751260219c943e178e9041c05208e26b455906f0b412a4f6011d11bf))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch253 : ClosedState 0 238 (0x401000040004000010000000000000000000000, 0x10011110010491118410101000000000000000000000) :=
(br 180
(br 52
(br 133
(k 7 10 0x2a487c450ce620a5a369864571115ac513920421293882ac8058107c421882948725d1bd160a164581a3221116ce0b7198b88185d00c4a55d1b50aace0b17146245905954141c6b02ccca205c8a03129b85905b6884e59c2cb391caa0b0515)
(br 109
(k 8 11 0x881ccc112241c645d0d80c23510e239239d0cc030881c6784bfa168721b5908e1f230cd4a068cae8884206384e40083ecaa523f07a701c2905b68be0b00e6652360366b0b112c918171ac2c440605ca41c649c270e444aeb8812d6b2058240b2302c9c44219c5bc12062193c8507f9547e0e6201a644a026d40e1384fda4289db5aca41b359f80599816024e2502e16bc02c9ccc4501b3843451380c0423853915)
(k 7 10 0x2c881591541c592a90c55b415205642a94838d83915230fc5f059c83938ac852133210cb2e20b05ca5b4359482a5939230d01221672f8a4091680a39590d64e2203e90dc4a035aca4138880c27048a9cb782c8567c5bc62c8125ace8e0d8812d069c916296d3f45)))
(br 68
(k 8 12 0xbe2f808e206295d4715aa083863139497c4520b8ac8ce1381409672f808557505202820e014e218b38081e8882271045971a708352016700e59752280e8216fe00802a9048e84e0955046d61b02858ea0593ac84e1f0e8278f0b0306cea0a83612820e9a0d9744084a291e21750552938a046c9c153a8e1810aa289ed41484867217501402150cc24747fa5a0d9024602c6c01311d22c0b3106c170598938e39f0591a28e2009485c04808e8128b1c45236212d036256b08d8c6b7b3f86233270b4111)
(k 7 10 0x3696ae22c81d9c5a83af8661901c2310c080e0371e30ea2759018820ecefe01c8c322bc540e036d08c33ce01db6243a81d54ad0db54d053c20a47e9c2a0b8a7239f45052da1b0a48c14868c9380200e067727191d11)))
(br 188
(br 68
(br 103
(k 6 12 0xc03d10111205048388a050481978094483866069a08c420a08e0514e13b8496835c59983b9b459dcd6139ae04525f1ed92e2622111)
(br 139
(k 7 9 0x1496a085c70f48bc2c058bc1c2f878e4e2b2da349541202d041c2905ac85203824e4b46c10dc400b88a4e5646b1c8921705b8889187738cf82ca13f8bc1c0585e84fe2285cbc0c171131)
(k 7 11 0x491182e04ac9980e03169083e25015641f0b819882e09144422208c0407ae87c061208cb45d0b11a7024048389247112305ed107016ba222e8499f082f070521206094ba162262822c84471409693e164a423710b26b23812d4705a460f9997806111682e118ccbc0916a3f5d888b5902c5a1997848292fac85e38a38891f08fe030ff3e17113145)))
(br 122
(k 7 12 0x5c018fd381f2307ccc5d129dc1206c683e0633c2824f9276205c8f85141705c3b498a435b439388a48c08c126f903ec3477018245c649c0100e4104d4998849901f71a7709c0c2909191d)
(k 8 12 0x908c4e090cc421e1a02504009993838094113ac827b50314c12208382e063185d640101fe42039188a27190d09c12025041c19d38656475228324e1a2c484a73305c640fae8413824930f0d1541c7708425649309dc40c1083c3409590842719031fdbf84513d287205090a719104cc2413824cc09190d0f012827517d1404a08331f45a70342e4eb20b83a27090708a17a505c1a2783f4e8a048e9982e1386874640cbc172a8343a1649c3a360294a8d59039180483a082e4e1d08a1d13cc88aee8d048682e1d03194d)))
(br 103
(k 6 10 0xc0e4492a4302e88083321814540bca82e0933028189e49a250c1cbc34b686c4c9c9b4362a4586c3c21b6c4a68da09ce533a24a814a44302c09680704cd9320046c9c01935311)
(br 115
(k 7 11 0xb06c6e189c8667f5a90db40c10e6c0f1ca9886dbd6219fcc40b275901b02979fe7c5482d345e2e2a08617360734e7f9f53110848f118842c05810ea2304b695221048a8720fef292d)
(k 8 12 0x59164a636230aa0e1980965b40cc622e3f90818178f1982e1f311fc841c091377629e482ac86d8f1740a46212d7515e37c906eba27bb13c4e3652884070a844c415299b43f2fe04e12b20069dde1a4045a4e1e078da4e0e0389f058d92a14071c86cda4e2a0dc5d0f9b12625138d83c72a6226613c93f101054060583bf806154d05347e85889de151396da82d3324c6c42314341)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch266 : ClosedState 0 238 (0x10000400000140004000010000000000000000000000, 0x11111010491118410000000000000000000000000) :=
(br 139
(br 162
(k 7 11 0x1eebd2a7600fdb1c34bebc5406c682dac1700c450b9dca8550d00475ac4c16c24170483b688a171542e0f2a024630108a085dac41016030d450f61a135fc21553f27b098165506af8223a0b87c3b5eee27c5346824044d1797e0216822042c023a04a8c4901551b)
(br 155
(k 6 7 0x5412810ab322095634198f9542544059543a2a0588bb816550741602925541c0b1101682039ac7449550153)
(br 134
(k 6 9 0x2a82c9a071bda299059767e2a81e340435a64fd020c955dc340e8a80d430103514af5581a01a11703)
(br 176
(k 7 12 0x680c861d80c1bce4064301331bc2a8a81f346f3905c0c6744198f8062e0c832661a5e1fc647f5699cf8511445443033113e8dd105c8609030241c0907f51a02677e0267699004fc15031a5c21fc84868021d5bc761b1a068090d04476349e558f0823e1be947e09018b9543308a762096dbe941996dbe347e030be5b33090d19ab)
(k 7 12 0x1441d82ea25e55533b86b533b889021c9c4ecee1a2ef44955da99dca22a02c74150381e0282055048a1c82a133b878480f41010d27c34a0824045c390ec072a578e5762a6203c0e820083369174ecee198aa280a5b03c133933090d00554af5d95ebb0fca5c032a8bdc43ff8035e09ab12e71cd1c40c3339a1171999)))))
(br 115
(k 8 13 0x4a816423bb5868b2298f85c4f908d5420d5641b573a1bf44a63786f78368682d3ede4fa3807cc8686a16532f152ac5e10808eb48b20d0ecb23daac37a42b4c8b2a68d470a6b22d8a6f61a5e0a0742fa2ab4f9c2310e83a5fbe902ef64305c1a43eb05c350de12fcc41b0781474435786c0fd828a97886079ab78180d190562caf2b07c1e6a1ab843515054c6fc068c8b243004742b1a8ae3d593e5783caf079990c0a350da13f)
(br 109
(k 7 14 0x2a010863b068a844034a0543ade160a8441aee03d1c0d5d07c6c24311086d4da403ec5e565106d4c0cc331a260aa49d838bb15254b656004e40d1dc562c6b2b03486da6612974c4951292cd4099d8155d0d193f)
(br 133
(k 7 10 0x2eba024363e2c4344c6f5d01622091d691327746889bc1d094b0122acca881b5906b789931458220fac8da9809471654c6f2e924261a560a03607f8c5642b2a46c741403d1c3421188f80aaf078e8480510cf82c3890ccc0a1a0acda5ed11d15124ceb12ac164f1d16cce2a311703)
(k 7 13 0x485421dd14613623784202094b164861bec43147090505c12009882610808a818de03162326e998c42574350d6fdba0693c86089bfc0790ca60211bf024210108eef4812550593c019888636350117d8178b0d8677e04ee9782a050b844331a8480fe9a80d58220501c8621010d462158d44c06a78045f621094b1d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch275 : ClosedState 0 238 (0x400000140004000010000000000000000000000, 0x10011111010491118410000000000000000000000000) :=
(br 188
(br 84
(k 8 12 0x3e31590504562d20b8bd62310308a5622bf82390bf88822c6114cc2f311cee51126908f807ef00cc45dd40c445a40d808363e03ed241fdd174c41d045305d447f05d34172f071042e1da04ea20a8b6877e5310ee821703ec6444450445e4d170302203fa17c8c649511b01410d62677172b270812883fc0fb072946631004840c188fe660e0b8663ea30042e095d032f05e0e1081a68fe2f1142e090308412178380877274d2b1d)
(br 76
(k 7 11 0x890727dd403aa832350d1fd8b20322c421a138ce88f3d1558030d190820680c9f467dfc2c8f80e82004120e04818e8660289cc427191a8697809070e82e8687c3b122c8aa090d050740dd41d018358daa808349cac07cc442ea0c87d0402ba85d9f0cb485619270d2343310d5866312f1d11)
(br 147
(k 6 9 0xb9c6bd38d7b63d60f8561a0ff7507c0f81b625fd605c1a5fc28a07c2e1586998d40d1927075af259161218ea402574a228442e3d849982201211d)
(k 8 12 0xc8289c34a080a3a106341299299381d69264144e1a1e3a81b09691143519ba82ac93289024ee53227ae840e84bf80ff0341f69a0cc1fa546a082e0d270cc74bc1c4506874a61a40a8a410a68d04b693812049dea51a3a66038021d69210d21a0685c9c644423674534683e13de0e0344c59054503e0d8905caa0d057506b120714b520146954120a3a2540b84879ac4c412a8246c1f0b8321a550131a551d77272b))))
(br 196
(br 84
(br 103
(k 6 9 0x28c021a47e34884045410b882e4508405b40c129445d1203ec041dfc0d85d711d4e4c4693a8b612da061c4a66227c586c4f6d072f00e9e4300c6a050f4d)
(k 8 11 0x13117f0fe9202a3ac98c1602822423e0644c0e0304c062a2e14c4410bf89e7b1fb10051f0b9fc3fbc2193c0cc4470063d6d7f28c5e04dfc444f21a68b8aa28d234ac85369110022f26898fc543f908890f21855ba660fb746c4b289883a09462085c041902f462a0321c1e84086821701150188217077f0363e172f204ee2085e643ba08d8338705f94411bc7503177f6d1127))
(br 76
(k 7 11 0xfe1084e32233e108621905018de035d00107d646cfc2a89202360e198844d04770de921f1b0444c59068281a10a983ee206ea779c4ee2a976390786cc83894c530f01410a60eaa364e0045f64f3f80d884045f6220ee033938814c4111b2f1dd1)
(br 192
(k 8 11 0x6dde1e2e84c55a407c6d4c1c0c4a41c53153f124130f83e064207c0cd4170f97482660282e1f03317514c864f85c3c3f164146d3881f580a1110c9e0662348a623de1f85c33029fe7c55140d854010f6905414551fc9e432f070f6663a9a8ea62211b4350f09031d27caa2983c04813b83816221c83c0e1328141011b02420824045406076d330296d1546d4cee0661d6d533b8a8ee223b83a177103311bc6f078081c71033527)
(k 6 8 0x1fc4f4d0bec0d49e84417f9f07401a28744f4a139645314c9c860e389fc8606620e9040727332f))))
(br 204
(br 76
(k 7 12 0x1043a389ac210cddaa434751d43405005ac74ac13834642729daeeb3e22218138d207138d80cf8022f09c447d042101564079c40ab23e55750420795898310503d7406d21081e56ea1c4d6622b270d11230bf8a65e0e048040c0f02802d6560becd72f111dd1)
(br 103
(k 6 8 0x4213cbc0944bf8622108536747f204a65fa20e108245e13a684e439784e9a078240e217fd10300607028791c1b272b)
(k 8 13 0x7e031fc03298fd88066205fd59050ec8606298a63f6216414c74402ac80a220295ce82e03ca623b68fd883e6208ceba8158d8a41e15898560b838478429b483e0fa21fc1c221e83cd6573a5fd0ba0e628205c62220782ed6562681c1d45d340c358083e8a00ff134d172b23c198f82c2eab478c8248ce3c5f9428aec0749177f116d14c810fe32de5311049713b0954c1c079c45c0c098b8763d07812366b412bd127)))
(br 192
(k 7 11 0x2e2c90219108f9021917750564e0509c0c771583c7f79a980a522e8a0ac4c310db48293783c2ada1dc446ce52f95938008da98025f2b07410141b1a8de5369028a8ac368acbc1c211a8025610bf87f2d814c47f332f031d)
(k 8 10 0x281c2a298881508b48ea1d07210141e3a8a934690288e481383a0e661e20914275b3d082260b8741c07750448a1d0b93ca88a1341c7414ac431a41d889382a06139a4063e8a0881900dfc442893a68b88a090cc447dd40a898bb1529b48fc0bca8ccb6430700fe80958330104838c619858a92a5b05ea2660cf95fc449d04691581229b48a84f35d0cbc1c22d18041504bf8ea0bca8ea097f1fc4f1fe99812155b2f031d6d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch289 : ClosedState 0 238 (0x400000040004000010000000000000000000000, 0x11111010591118410000000000000000000000000) :=
(br 108
(br 172
(br 115
(br 138
(k 5 6 0x8b05017be6a459c813b49a87669391be16ad436d)
(k 8 11 0x3a806757110ceabe3d86b150d1310c43751ac4c0d2181b0e6a39834140d8fec6b07ab40b397306c6a4081626d6436d27e9086ea3589839e88d61521b69c938ea13858b627ad04ee66d5f0e6d6332d899b8271bb3842266f9cc2cd5bc0721abead270d409731089a380a37388d41b1a8fec314586c138d814ac0d048c85a6bbcc340febc39acb82610c0c06ebc39a80b02e1cd4362d8cd5a864e388ec093ab78665b13376d3cc13cb84e6fae35d7cce55ad813b6ebc787ff07fd5be65ff00c16218439b3709f1732f))
(br 133
(br 123
(k 7 10 0x70d80e1b711542e314303746170fb587109c58ac1b4e84c3b1b98dc63c2f9c45e0e09eac63a76e888c83607cbc1c3b71315b04e0d836da6e224d018bead07cbc1ccc0f978062d7135)
(br 95
(k 6 10 0xa270d80c0d036da5e0901c1a0317332640a048881c7117818c8161444e5e1a3882c5e066a3d81c060d212ac6719178aa09f373)
(br 91
(k 5 10 0xe21e6e3882c1c0a378d8d4398295a0eaa064666e0500cd4362e06ea51a0321)
(br 103
(k 7 13 0xd635a59020a03415bca2710a20f4b83809ad8c8ded93b999b80f0700c1e6ee3321b81cb1469bc14710f0dc0e2c07e6545f9725dac274b92f3a0a5602c1c0fc9172e0a4e8ceb18109b5827ca66743c6f04e6f01b3c0916266e01b8b980f270e206468cd764e0e09806e26e0987ea24e84dbd0db4031cd9c01dda242c7481b89a855ad3cc2c5b19af8a203711bace17131b)
(k 6 8 0x108632d018b95403d7d5435078580fd80c5d9c9c0c86c5c1bb786c840b7aee61a3785b43b78690c68064c827436d0d0066f0d213343603022da1b27173313)))))
(br 139
(br 97
(k 6 9 0xb0667205016041c83ccd7c1612058162f730ee166a2891a0119af86616816d431ac390793e40b9c83e642d85ce4058eb5807d85d1ce6144e4c66686da3595463433513)
(k 7 14 0x25cbc409bcef4a2221808b4952da5c090399cc809058881407ed2a1f90bc17da97072b0ab020a898d81301169a8332d8b60d9990c1cbc0b1bf489408d2436f1dd2888155b0b83616434d1ac8602da1ec861509568aa890b10cf30b1e687c6ad0dc0921b697c08124310f8c0917fcbd5a349dd1edf17bcc2e746b0556c8626e6128ec2a072142c131702ae6075549))
(k 7 11 0x2f82c840323a18350297c7c2424d3843ba00ade43622602d0c731bd0cfc0583fc432f1f9baaa0e0283c5107a380887ec146d0f6f0d40c240dc0e6b6d8f1ac09018b8c809052d9adcc1f3182e49a335130375b1a8e6d61b1303455dd04d8c1c2ec1c0a0f0d1dc63ba3b8c51c2456836160e0d9cc4c6f35434b1d))))
(br 133
(k 8 12 0x7a261ea58921f0510c4b3d07414b40ccbc7c3a0763c450e9a884b4490f5141f2581ff33707c16c4051d730f1761b2302692451345a4a7a05152541e1b02d1d6e8783e1a0a03cedba0d3d2b0741f0d0958c1d12a18921b8e87c1d1293ec9fa1441fe1b83ddc3d08c626e4bc60b8943a078f9d8886e8294496aa0e6ab1a0b1f154554682d2c2ae696c2b4cca87944dd1b1d0921d8f0921e2d8ed283a1f310ac9a2f332507)
(k 7 12 0x2414b10a899c23fc89f2811583c4610c444c430c6160ff2345a0b03c241f639aa83e0f218b7ba5e0e098de1211c24b4430286c542386a436f090f0d40a5603fcaa218a75bdd2f07691d046721dc4c467a0f694160a179a8391e91814051e9a9683a0247ae6348f4b4d453ac4344c3c1b264e4399e898141e969a81a0d8e51c8c543d2588c0a0f51c3d0d352b45)))
(br 133
(k 7 11 0x160e597f063520bec2c440b0859d4e5a065fca71a96ee80583965fc052d08c5d3108eac465c5900ab2148f4160efe07c3a320c6a423174c42efc442525814b76408a3f49e339680b072c8445b7e08d586f1d09814ba0982c6c64014b59cbf0b35791648e13005dd0aaaa4867590155416ba1f11205ad0987e1e41f9a116f0b1d73)
(k 8 15 0xc832fe2b1c4b52e04cbb521905b9816352e9ba15137908c730501e2407118fc044683888fe4b9581a02c6405e40b00b9b48e8b247e864ab004b232fe1e81c5d86dfcfcac3f1c48c1b352d01cb20463f01152c94a0b077f1eefef12b097020d69c6dde5a02c1c4abb87f85bb02c6ce246237e158b41541caeec2301f6550708c0fbba2890a771174e37e46232e054fc15158e23d0ba1b0bbf11230ac4c0b6d6ec2a15e3a240d9e8883ec80b02c641c0106cac4c5d02c6c0113357941)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch303 : ClosedState 0 238 (0x10001000080040004000010000000000000000000000, 0x10410010491118410000000000000000000000000) :=
(br 92
(br 82
(k 7 11 0x2402a4d0bdaa80966d5802bdaad0c687b0950813ed4cdfc42c1c81414f683f26f3a157b43903f26f3bceb30560a6a321ee843d82cdfefe1dafe6ff3b686741ffc2ff7f00a430dbdd0a9e086b0dbb45d0de78d40d059cd081b56bf5f)
(br 114
(k 5 12 0xc40fb21b28082d1baf7e0f8298d0d2ad595af311aabafba2482c090d07742ab5519)
(br 98
(k 6 9 0x4b1a5537c65bf55809ee2d2ffc4890ff6ac1fe97f78250ff6343559b7cfeab28fcc075c5d1c8652180967ccab798ee2a8de880d80fbb6f68d2798bcab761b0abf779dd872368fb53c7)
(br 138
(k 6 10 0x93e66e24809190d60fb8bbc30a8140276acc2404f686e71b31ae8b07940fe4dc016432cf982b89b7a4f71ace3a26dedc7)
(k 8 13 0x76057284502f2f3bdc154efdfb4229d8942c837cd0a0b6600b180a1914cc6365b16de7ae02bb7bc358baad05194b2725a22832cb82608056f190d0141b358720aca1c86c0a92abee563fab4696188693e2009141a37858434905928023f8652557dc011488a093910c07e67554120a229249794892a8058215407c859aaccc617e6741401005121655290ca024485954e4009551b462daccc4164bae449dc0e93e47f2048d81d1fc8940112957dc010647437a2007ddb7b4f317fc4512957dcbb4586d1f6a62a994190963c737)))))
(br 134
(k 7 12 0x1d860e816825515016ca550500c0b4d45154bb652ec81358da088107c8daed0fe92a0acc87ff1a533b5df7686021c456062e0581ebb010d68a3b4050c0c553b82868022f82e012b9301f20b4026e5fbb1c415371589ff1a4a0b202be03441010fcbb4dc1b2b2914a2d00834dc0d2cb89ca560ac60ffeed714c1f9a73708602070a4357c1b035dcac0b90c046d0d3fc1)
(br 78
(k 8 12 0x370d80feafa3ec038ff3c172b4ba1ae2371c62c37ce020d38080a1ae20343f26f67be1b82503f276021722b883f8e94e920e2a90e2e021fc5d34ed4397c3705b41f0054907166e22b1261cbe02aa2693ced2b173b402f69f9da20d9a1dc41cf392a7102f69586622b5af86c9803ec745b4158856fe0e1b83715a0d5d181b7f1a5c4e35185dac0a03676e26b29ccd040401e54d6be214ba021702b883902f2a9c3122c271cdc17359c472050b695090b81583caef0bada39c72b0d63)
(br 85
(br 104
(k 6 10 0x29f3ca41b359d94e72be72bcc2d00afd834e5fa7e381a1e7bb4e021d81454dd2d7115562a3068b4bf6e809b85a0342c5b0206af97edf3faa9dec7012b)
(k 8 11 0x33c6b3641437da1f8015d3b06c15c406a2c3652993703b5fcf1b20e1bed03a02450b815c44c8380c294c809bdf87e1141f9711bcc8010d0d8bb71073b0dca5b4370d8ac3f1b8ac5fa438fc06f9984dc610342a9c80c395ef80e115ac8602218dc35b7040d0093ce52d1da5a2fcfd4e7d01f30027e7d27d981b012a8412d2a9585af37d2fd3d4c3d85807028aaa81caa8bed321b0fdb456030e0cdba0217edbaa10d5f93))
(br 155
(k 7 10 0xb955b7041d208122e2247492410b234822092695541c5514a3a862288a43a5198585c71219ac0fe90e94170598ccd040476855053700276e3660282b4101930414fc70142ee23705c8256c65a2f8a40a238054a336359)
(br 71
(k 8 15 0x14fcbf5fcf00f9a0387ab40b0eae9465ddf104161d0bdfb883f95d9c40b0087e4dc5f6fe08349ce39c406b8d994c018708243015f930432c9caf80d050b886209d90ed202e237630526e2285dc5820edc45910cb20272009bb181e1682cbe722285dc64e2c8701a0187df1042e0b0052df7ed082030e02c1401390e5ad4cbf2630434b202f57ee5a01632b0860200c381abe22c860200f6876ed1f97f3c0ec34160342e77ca219069c05c4ed37b3034b210f5d4e02c6135842e86c3802c65fc16d)
(k 7 13 0x371702e55375d0741c63838ddfc1b8f82a595d0741c89179501a3e2cae81c2ee20e954150d1140216176b05c26efa043738d98e83a43c6804350c36e39c47e22954dd6c0bb88092c8ca091f950b8aab6720b9b86e7f4a9c57495349dce20e2f839871743e2fd36e098ec6d60030fbe1dfb50e6ca9c980d00fbbc4018763052b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch315 : ClosedState 0 238 (0x10000000080040005000010000000000000000000000, 0x11410010491118410000000000000000000000000) :=
(br 158
(br 121
(k 7 12 0x7300ebab48f1923cc7e215f7e68f1558c5553373cc0d8f0d6188296fcdccfcd702186c6ebc791e322200e4f90fe9c639a3b591e860867bd70d2482ccd7c0b02eda2b178181c6b99802c68ce54271e1a02816173301872b5c67882e6da1330c87bab730acda338709fa0b95416da738f4d)
(k 8 14 0x2c2e3981d542b1f815092a84d0a84ceb38ab5a1a4241555291ec0255155a43b1b21e242c0492e0e1fd02c01316b01ccd7c0b0b8aa0b0bb58067322c362ab6263a158fc02849483d9984af8d60519858736b2d80b27c9985c4c3439f19ec5f311cd6c358a8d63d99af8681b0fe814b6479cdac2d14130597c5f0082c012882c9f2622242c5144ce97c198694847998689c582fb79b8be0b23c6627120357c0db4131b43))
(br 146
(br 163
(k 7 13 0x5f478be3f9a8fe478f0ac360681c03bb351fd8a729cc436a601c1a66be03834066b2e29bcc0d8f1aef8ee1882c86064797cac79d69354dcc9f6184be562185c16551b016258f2fb9e8856058282e6a6b017aea73363204617f1d41a0682d9426b08b9981a6a058340d03436d)
(br 155
(k 6 10 0x2c2e2604a04432d85c4c33169cc024d0b07f82639b2a38162d0080bd7732f1868df76bb1c024d55)
(k 8 11 0x6522c2c0d17dcc632fcc8ca978b0aa1a6a36a2c1d0bc2cab02034d48603417aea7335f897712ebe04d02c675af89aa6e6018aa1631898c70257af9a8555302d5ade1554c06ca01af81d11156b40d1f1d58c4e2dac55156b4d916e242c2add98c5d4290e2c5d350873221d7b6c087721b6ab43547033d6468bf5dcd7c54652fab40b568162f56c091e6131b28e61f358cd5abfd61a80b812bc2212f6b2c78cac21791c2f1f034cce6bfae5694c05b6c78656d614d2b)))
(br 150
(br 122
(k 6 10 0x1a098b81b13194ec0f25034431d0bccd286507e95a652fbdbb8071d08f5f0986a180a5b24b2c6833bf8bb0831984cdfc5fa70331d6d870b)
(k 8 11 0x1f31974daad0076d8f31f886d1dd1a0b350d1b46d8f0521a6b8f4e3290c5d3694e1303c2cd434071740f320281e2c130261bbe971dc5fa6bd6095578586ae86c6b8e9941cae1c0e83a1fd074cc1c3987f46505998d80e0b11434a700797d7875535154010b0661e336348e336d0d435f06c5f234171e2f8bb3b9ee60beba561b971ccad07028e61e254ace6ba2fd0758e4e994ac335f03fa7f19ae8be6102a0f2fcb1e3d0c550b8873fd29cd1e130b1b6d4d))
(k 7 9 0xd21a054d2027310cd657a59a4357c0b8a9a409a58260b2fb48681a8101e1f0d5f038705403e100d5f037702c2e85c397da4009559c5e189557c5d31858d9582a0a82aba359505fa35af103da568bf5ac036d3f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch323 : ClosedState 0 238 (0x10000001080040004000010000000000000000000000, 0x11410010491119410000000000000000000000000) :=
(br 155
(br 153
(k 7 12 0x14a8d651f13cc6821d294022e2287407d81ff025694e954605f6f60216144e58d17c160249412951a5680302163a0e058162e38f2a2ca505afac840807b5340140a788e2222d973c2c8285c4101204028ae25a329ca190b0f6169a7d29416be2c9940b457173)
(k 8 12 0x1020217c020e2f805a48900856042c0047604e25f3287169328cab244bb8240ea14442a4280c085d78aa592642c00a1824aa590ddda2cde85c082e4085954b2516510c2e7700902160380eeeaa59710510216048080b110b4162ac680b885a0588812550153930d2814105c82ee0a80eee015940141810b1025a408a80a1777550664b89a666b01410900202b2a38e27d495929))
(br 92
(br 114
(k 6 11 0x288ec2a0891402578ab58456b07abc45e92bcd79e0a915b7bc2aae81e0682ebd0c0f12148167622867bc550fec291dca9275dc425abddcaf6b1544aaf1511a0b552937)
(k 8 12 0x95500aca0294a2634cf05413da320bec897b01cd36b028a8595a004ed94150b0150b4d530a4190b89110044487fca42180b387f0ff7bcbdf495578290f176526504413d2d7da054d61fb1ad973c359489feeb6d3f0aa8932bb8160102c940555002559d005962dac2a8967401811144a55699dd12162a3281d009b45512aa526e1552c76219ac293701132774b22cec7b194b4554951050b4fa374501c867d1dcde246b1dd2c2d51004327b0642c652d3b1171))
(br 169
(br 64
(k 8 13 0x701b882a29370742e225e83a220b9555a0b32e781d07174345d2d05c3a22e2068740f0b37df1ad7a0882a16a8ec82b7677cf05a0a450b4062e117193164170e8883a3d8b9121602aa83abf9e0e85c890b3702e0e2285cb4171171bf0222e433583f644878b62ca49542957868c277018ba888a094480e03bb8a84475b42697e41d8a657ac3b3adad4c4d3283b8928957ac239e0155ea2579d83a032bc161ad602abd020287ec56f42937d3)
(br 78
(k 7 13 0xf5787e7645d5783c456b691ac2b762655e0551006f64fca9dac05368cb5e7657814574ef43f288ec1d88e98054b17c57644c8add80e0577cf0959e678294e2d815374cbb4a81c2c9487abc09328288c480515358a40495454ee290fc86bd9196ed1232bb91253d66e0079d561dc161a59092ee0b1106e2e4503eb39c5e3d9244794248087e0b11a771)
(br 85
(k 7 10 0x1b86d870be587d635d38111fb689e11cf0772a08bd8b5c46fae1ac0c2fe782e0b711b838bab21ec023a237e799fdaee3058bc111bb5d9584117583b11cf1ad4c6d578b2a26b0ade8552937d3)
(br 71
(k 7 10 0x12699c46e2e028020d2989024af591740aee961283a0b090162e0605c5aca0b016b0863a0f8059400a18696432bd964022ea233f4c9369caabc591a4e21aba3b9c414ecd30bdb4590fd80b02ad01ea72646b4d12770b15)
(k 7 13 0x3882812552c8ba2a82bba585509378946f1280812450045c0dac3781534054f2f9b2771103a0e6d07abc0b1234c1fe991ada72e44d7816f46b3b9f8550e8342ef60285cb42a82a4b8a885f016f43f207ecbe2a97ceebb93cf1bf3a8107ecdcaf02e98be1baf5d44a0e806bdb45469ca8e35e0b834e2ba449dc0d71053b)))))
(br 176
(br 157
(k 8 15 0xb82c592a8b25521c68b67d21a49144a1e3e926b657a1a88b20b2a8062e2a9f50d9c7d00c34aa0b852f4bd2ae98b6437716c87123a4285c070bbf9a68995075a601ddb58d34d0ec3a22579bad8c83a8501dfc37953e876af30ad95ed624e655e86622bc3ba669f5843698687534d321a7859d37d03a9a0bf3269e7d1764a239e074462443176765682ebf4ef405ba9d62fccc9020baf0077677293733)
(br 159
(k 7 12 0x1cd6af21806613b8991ff9aceee23f1c43f22e219ac02590fc35141dc69847ede0383f61d1c50cbf1220995d2075acb79e0a585bc3bf59f82e4303694297715682658d308ca410350cfccc490fc34a5308b8438d1d8f11)
(k 7 11 0x1c5f990f578af5f10c5f388384475dc5d499da0e75b943a2208a257c071d6661f4287445c4388995db886ae9765b177c2997107ef3b05cbad32ed640bb88397a7597dca1d7111082021d9dd5e1b926e3762e0903290f617016768a1a17c86663101034160b804c20be52f90c7738816d23a22104af853101fcaeef64cbb29388b9761202f269f945036b)))
(br 183
(br 78
(k 7 10 0x1da60dce23aee025740a2e81a0aee9617f3c088fed4e49711466303575c7bcec9501d09890f00d5d039d80dc417372901a5b1116c1a1e44838710d5d1a77a57b3c442e8fec92e2389f8b82e0d2482a887e16f3c22930f01d112fe78397acf0503b7ba63183f63b8781a17bb2eef4091dda6161f93715)
(br 85
(k 7 10 0x280abb711674d120140d16aeb89d8ba0517cec378977254072e80d12e237290d281435781c0d5d33f4c0d1682a88930597f3c1149d79760fdb3c14635783f622dd9b8373ea297a011dd315)
(k 8 12 0xb4c06c686e16ee015779e016bd02bb711974c5781434af02acbba585d038025ae23ace5719f01d7ddcec9508217017101aba0f8901e160786f762e06520383c1d06c48b207a080886af0781c2fd3171242e3ba343415440fc3d5f260443c088781e242187816f43f2014161fb09403279e0ea555ebb03f6bbeb1143b1202c473c410b874177ba6408951a0900912770b3715)))
(k 7 11 0x12616829135e962ec140e0b5740ee276578151232b94be0397c11711d3b7705d01074442d17716980a3769c49488a058bd857e05c345fbd88942d32d174047402efc4402bed61be34c25910c0ad30d0fc17712d510dc0a33889110b56ef95a0e88c9816c631b086e0e8383a19814ee890b110a526037e02abc5529d315))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch339 : ClosedState 0 238 (0x10000000080040004000010000000000000000000000, 0x11411010491119410000000000000000000000000) :=
(br 140
(br 134
(k 7 13 0x169d70e0069d3c561642ece2a8985a00a094889011f5cd96ac0544c5cb237c89638ac5fe0545fbce9a16112fa02224ad35958417224940a4482a2fdc714d422a82a291706c4bb476badb41579daf122fd2b0030a958bf71d341ae8fbbd15417d60b0e224940d0514a782e31e04521a0aa2406821dd2c3689657d2f)
(br 162
(br 84
(k 7 10 0x49642c80c1fe6f17858fa671790a051d85c083a090742c53478b8334d1341f61997a08986903824748f188e707d91c5e6682520d83637af05c6e890195e9501290044dcd2540c0047e562cec0585dec01490565)
(br 104
(k 6 12 0x640a82ac74483fc0fb0b009425a3281f632148e58e1682aaec855126130d1904cce5beef1ab)
(br 174
(k 7 10 0x5a01254c76b0d64a6e004ab26363ba2c32bd8b5ac17640692682198b96817131f42eca0dc9808f7a53989b1eab562541fbeb1142f2e3283f60a1140a173e80b0fd72602402173908a0140b59d902650511e9b8e2fd2f0958e3596414359d81a590581104a44a9ac0b4a310163d941140bd6762281882451b939f)
(br 194
(k 7 12 0xaa72051dc1267811047347aa9b4a419008763902aab280d2085cb40955130aae7a519855f71947c98d6af1c8ca0a1546c150593d924c02fb8230e069079e3429099bc22148a815dc932d02a05f743bbc0541fe6ff70161f942c35a28fa2e073e0c9cc058a9142e058f0cf9c8f7d1042e0d0bf51e9a0080c0194817bc0b50a68aa01d7872f)
(k 7 11 0x3c42caa2a8c91a3dc3464053ebc5eeab563afc439c2caa2fd4d3e978fa0b9140be21102cca02b78068e1d81557de7c016955402190ca099951c048903ec2c0082aa89302f78cec875f3999ce326b87605f71641a11e78f00b1e27e8769302affc5ae0ec0aca93e7a59f39c0ba124c0bcb94817bc17f82ff73c485ffa14d1546501d72f87)))))
(br 176
(k 8 14 0x13c321bcf80106d391237ab0890a99a78dcbe744ede82a01949b9f7cc29c34647d4f1f554bd0aa2a450cc5d129a3591c0d7f1ac5c17334f06c526e165dcc7090dd131a037d2f0dc1d89806538e1d9941b0fd84ef4c71b8ec07db3f1e036175e02c337a760181986844eef5133e00fbccfeb144362d9d80fb4229d86c22b58180bad9d8ade84d3b116764b96c76f624be1c1547a1451250cb7a04c5c8f0b4d05d3c0b66a2dca22763386e16131d0bcce19a3d95f428888239e07f23e93fcec078e372961)
(br 155
(k 8 13 0x530a50240809b8ab4fa99cac22200bf7738be9466c29a004b2a663b0be893bd1b9f413e4f67b43fb28a4089d8e4328882a3ec2081f620a38883a9f26a6004dcab4f633941df58162232de82e0b27da6882170cc2c3a9e328a5f5853fe0595405b0a68faed02cab8e0e05e7c44224e48d056505acc78c7166f63ce713ec5593ed2f5da11873182e65678ca0fb611923c4d3ea98aa0b6373)
(br 169
(br 92
(k 5 6 0x5686e2629b2d591e02a984432d79bec8f37d2f)
(br 64
(k 7 12 0x12b59022a14c48589aaa2bc0b7aed1bb1c6455014342e9e034a71719278174d55ab0b63a5501f6ad6b902661a0c86e154480ec40b499956c5cbc2fc95e05eb0e727c4f59c8526e03f6130d08e395e014543f77a05c0c17da1ca045265539f04d0b328bc5c657d61)
(k 8 13 0xed22417c7614d0bcdc5319584440907292ca5907c390a839ac0a1602aa8d605171543a0ba2ada7fc37367b4288a765569f5331822638dd129a7d611ce9a5e3653fce13eac5f3a049949f17859649f178ba986e4f630740b148883a0b0ba79f5853fe6615414a9a04bcdcfa44a7cc2221952629d94f8a7530d67f2d9bf99789e11614ff9884f088292fc9b8d61441ff5f7b3a364dd8c4f8bef61c26ceb9d2673cf8334d43978934b04d262a4981ecf68651ca258e05996f53432dea244465376119)))
(br 183
(k 8 13 0x4d0e4c263c70ed3a72b08880b39149dc09153709f562f01c5200a7ce41751144299f3b530522e1d1fc0be5110753c8d05ca5f58431ead3c0137634ff82e8d05cbc1d1345e2ec20b9067c5929cbc2e3c308887229370dd3a0dce4372928a986ec67293c297d614ff8370716c9f953e818fab2118f3100c0acf1c81d614d0a206578b63a0515bd1442a0ec4b3c446131e38654e9c8aa172918c092ace8a9b8c81da9a3c441d328770aec8bc2c952daa9b8f32f7d73)
(k 7 10 0x278441d8e54c07eef5da538f9f1ac05512bc0a2a638aa6f3739d919c891d8dd94370a85b091e47872a78e309c6338f4f0546f39149b94e758e43b1f0e5e14c53113e8aa6f560171e534d31c04b5856bc0b2a9c9bec8f37d2f73)))))))
(br 158
(br 155
(k 6 8 0x24aa2a8266420888120208824b5442082c440268969d87601194453b0b005549907ec01952d849584f2d02c1d2082ccc0905ca88882494a8ccf5430153)
(br 162
(k 7 9 0x1a01002179501b2a9d6b13012450bca81206a285daf846b055a2daf5710023a1ac0594e12d9c4d62e5781a176b4503384b66cca82a09008e85a0b00b28be08854653e3580a080d191ac053e0b454b)
(k 8 14 0x1948a76038022a03404120b838135e150313cbe9f0580b208c62e9f90441f2ef01691940741228c68f173b004a24b05c8a21808192a712d9d9882e9502c450488a09690d0b99882112285dc4110a89a11ab047756c666406899444d008e20e0fc1232331c6843431d5889d8016311486be06da0245aa2048be110b2aa982604a89764f8b41686de960b82e663484e54455b016220b9688a170d713b8b)))
(k 8 11 0x1441a0a80236a60a6be05151dc6f44133b88f110b4020aa20b8351729358186b414b01a0305f9664e56d1148f118b3b07403e41fbed8b04ffab034bc0e81e89a8a9f87715004635187e34052d05a586b452ac5c0c2d0588141011462a01551b02ee2358a95e168375caf359b7ac06bd5c62cf54a81af571368022e86b5f29d8053641fb15710b4032a005043a0880435ad2c453295e6b17033f2b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch356 : ClosedState 0 238 (0x10000001002040004000010000000000000000000000, 0x10410090491118410000000000000000000000000) :=
(br 92
(k 8 15 0x12c48868a7085eadf3052a47b2a968092ffbdc6402aa80a032289465944d9ecb41d19672345a52a3556b4c3229ae1201a3413e25e142339279f284bae3f9bee737f24645d22897945512eb97fc2283fcde55f70b371741d6f094cd078e8a824fc2a9499d5a0caa4cd8d0740af6ca6fa840917d9428fd0b4d2a4f63da3552ce758fe468ff7bcbdf41563416961292c06de11aaa0b5d89094542f455f)
(br 113
(k 7 12 0xb2ba3e9641a0aee290141a596b029093ba29c671a78ee55715e9f4155c770aa5967248ab1a0a54a28a82a5519d1215590b23e47094b115322e8545d0522bb84f2f2cb08450aa7a8c0e17624de388286c688a4f0748afa5aa200ae3de2f5c43c960486e0f451f414a44f238babd3e8289e8aa22f81d8107ecbe6e2199e0b7a7d1503)
(br 85
(k 7 14 0xb95a632b4c68e0a08e2a17510280ade031d3355aa30b9299aa34521c6e3e0e85c635905c0c372d0a4d61fa886ae8673b219fc6505c380bae9d8a215433f0743e253700f9a6351a790e4f2f6108a1705e8c1d0f85cbc0c0b929123a1f071ac5d3b318ba054759bf)
(br 78
(br 84
(k 5 5 0x1d98c3b3f0161e369d6ae769a3dc1c1f0ed182e1d4d37)
(k 8 13 0x17252487449129743f1f7f18c5d370748a1f0dc5c0ec4034385d3b079f97c1f4f324dcbc1f07c04c5bd878ba1f3b31ac8ad1d0060a091f2e8683a03c6e2e1b95c7734175d234893ffabc962591406123e9a06e4a452e83a0d99a503a5d89074148aee8d03a0a45052153717030544f068b914fc1d1628d4b02914063e13565187c5f269461f7b1354efe1e0f9741d1347d5c490f8741ceccd05eae3ea34f03e17031542e1d0f8382e1f054ae3b460b87c7f0b4d370143a4682405031f364061d5d0da1))
(br 134
(br 157
(k 7 10 0x1705c8d5505c7755470505c961dd54152437c680a2797d4407928911c0f1573634de03e11d07447552ec2c14b082c5e2e4a05c177611d345e2dcd0dcd64323df8439925544471b8ed18e14d0bdf4512d0f45)
(k 7 12 0xa0bd888a052bce22fde0f89ea917e11144ad60483193ca494e177818b8d62d85eec033be68664a90e643b462853c7c0fe4efd63f1dc3f93702ef43d155c551280f1d0cc7c24de0682a583e23968034f28c9a2797b08b45c19514cd1d2d6f0b40d3183ebd4fc93addc16a398c2d4f06b882a880682975dc1d2487d1a0fab9644f2f86a880b1f2c8128d0d2989))
(br 71
(k 8 12 0x12450a878e20a87a18061f2242a4a0e44915742c8354405e78a8282e02a480317048f912091d05d120790cc62a4a5189e3e09fdebd1f9c4bc3d155c2e915dc09228be761e2285ca4448e83a49059291454dc07a88bab2288ba76060182e27c49281d0ff19f414278f86e710f45570de031d176ae4a51aec1e8a2b160a85c5f1ba28ba99175dc1d669163624031b8491a53cf8890ad3a1c2e840248a1737219740c1d0b9041c890aacdf844abbe80f450bc74ba07870ec869a078093b031484a1d1537616d)
(br 64
(k 8 12 0xb821d1ab8dc516b05d620597d262a1e8a2b41eae4a00c5caa2a99524bf07a2828aa175d01c5110c547689cf13c0ba8878edc417c55137e6e00e8c37ad0dc17710f571d0242e3785c06048ee2a1e3a05cec1e17cec1c8917c550c943b1c43c471c43d5cd63e97c652fbb5350d141d8b8768a03544ef12ba1c445570f0748aee0b914a40b9282e4745024c2a11d15376d)
(k 6 9 0x15433593ab10a87a28490b83976710f2505d74552e8168a2895c2a920a1d80aa205d441c02a881876433183c436d114de0337151b546ad31817710f571d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch366 : ClosedState 0 238 (0x10000000002040004000010000000000000000000000, 0x10411090491118410000000000000000000000000) :=
(br 152
(br 134
(br 138
(k 6 7 0x4a2a0f848062e264a4994d8781ea28a0c23a2a018b81e1d0ba2d080b0f248a229078f851a30f85e0b0f45c1)
(br 146
(k 7 11 0x8e521925e8aee0183f3021824a1f43e0b2f45771140ef40581fb772502c0c1f1dd941636108920fb1791c07ec0c163e5312409944503c2a4a0ff2acc28e550363e02ded14bd4c058f8748960928520b3949e4d2f459b)
(k 7 11 0x3d41e4ff7781a282883c9feef0309081030900d154c03e41fb1fc8a3eb12609dc5112a983a671482c27aeca4162e269560b17a7a2b040c631dc7d3a0b1248e588347ca40edd83b461946c0d291f8707c516502ac2160681a3e529b13d66083a12439de9e8a03f25761b3750e4f450512f4f170303e308bf5e1c0687ca53c49128741b1760652511fa789bd)))
(br 104
(k 8 13 0x2d0c82b040b0c819035ee094a19618711206ef5ba0bb2029531202d3d59847f00f94130cc32070e1dda4074f82e21248e362a6ad8207fc36898d24afe09f2b099809d4d5c78c230829881b1d0163e05b38282e64ca8a41fb10d8987144b4928c8886647539fc3200f668418d086f903edfd8433908cc0319ab4f2740545e64372a04ec43989a48768b048d8c10f2062c0c1cfad932a0ace94c941fe08436331313d36c1308e87c0b30a4866308c9283ec9b1cead54734d8660b654a63601909ceac21614737)
(br 129
(br 115
(k 6 10 0x3ac0d87cec3df48bc3c8e9a338c92f0f0532f33697d0c442018bc26669e4e8268e188652fca25371e9d22c362127f254cbcdc310a46d0f333f)
(br 95
(k 7 13 0xecda9903f340f0281a971a04fd46e098dc7e1f620786d8d04b2f0f06e69bb632a662779ca617b090962472c48e965131135cc6d03ca3328b0a60f28cc9b43b298de2ccc7d1b988c242730317a1e4f7989e278c8c61c3283fc8e1ba24bd84cf0dcbc4231531b)
(k 7 13 0x550b852421b83c171939884550b9ba423610836340b06c062e01a5434cc4c172a81a662a8d9cc2fea9c9fb10c26fba421c9cc111b050617d438ddb4410b8d8a66121034703cda21294531bc08541a1b8fc3c4b028b61e7f9cd1ac1136ca8848b108286e6907f27e1f62198841e39885160b1a47a1cc28e1c9265db2878a66121031d)))
(br 109
(k 7 13 0x3626458cc94512542883c65243f290d8989447338741d4fd818b8368f00c8461298dc7e668a749848b771144a058da98a605b09b81d8f2a4c20b33092a21b928c9f8882221a68169e01b4e3719f300613a702603e9e104d2bde254367643278dc763c01826a2360ec5c381dbbdd63332288962c433a13fac01bea1c9fde70bbc131d4d6189)
(br 159
(k 8 13 0x182420863624490745355150b8381f95ebd48b0d93a42ee1087c2e24aacc9e627c7968220887ec21f508421c90ddea9828bd1d0f83a1f8910c368ac10b81831450b84f330763c1719111cf04fc1760886471d95617b9b06754ee20b807830e0bb0534050be25f4050141fe47110979a1722866128c888453139e09fad80ea1a68441d8d884060b874ca0a6f909a116704594211307f82e44815f41d10c2f9170fa683e228943e2e9e5e10a38a31d228622e18e083f8f99a3c1719113f61)
(k 6 8 0xec1f9d8373b0f450ceee3b1b08b32551247b4577051c4223f250ca0a1f8c2e237451c7040f1703))))))
(br 108
(br 138
(k 6 9 0x133703cec060766b13229b8485d2b0741d3b01b680d710352c06663139a88450fa888a29372ad0203dc5440c0342c745d554b35)
(br 150
(k 8 13 0x14361c46d0c0182c271e613706cec030231a38845dc06b603634070e2684585442b1086c5d0741c8b3717e80e0d0dc0e27c988064203974ac372e03a0e7605a184597e69cdc130d6d1569a25cda86478bcdf5c6ba1f9b9af82e8681c070e2e81c36be03f55209814374a3686d16ee0cb08fe19c3858886d0dca80a1301c59bb1814f199c160695fb873d75f0031f02d74361c07e34160e05fa6e062e85d3697e3544ee290da735)
(br 146
(br 134
(k 7 10 0x54d63b80dc407d9bca78c408b64a5a3ba041d6f730530206ce057ccb10abf85873d71cd47e6be3fbcc034c42b7a05a0453d7ae06af978162f02dbc37c682c1c6b3b8a43403fc0fb378bc54362903a7)
(k 8 12 0xde367100d94f36e8ec37f6984a6d6260ab24290acc852da00d360ff379546c10d3a98ba1b06c4c8103174521307d8031d6f2ac5b18ce179bc740b35c3219d3a3c74444aa2c741c2dd88865b03ecdf4616c74bc0c35ccc4c331d0d0f7ab0ce846405d681f60aa4f987703ecaa6f8d4791a332fd7735f00c551b1ac3606c682e0d331300c2e184ac145b19878ded63a2a8c25e3e3282cbe0982cbede1363ca65f2f4509))
(k 5 7 0x5187052585ee9688167306af86d81145d2e25f87030a25302bd8be87dd12c5f030d2b))))
(k 8 12 0x5f1b0452cd20b53c0df594c4414e44586ce6738c8880e39ae86c6abf121744b4a4c8d434ab13e3c6f558c8885d12c78d4b42abb952192ad284a5a08a240a160f826328da384b99b8a214c6c2a51052581f470b54c1a4b14c1fdd07c4217470142e1a06560d86f8d1bc2c21130ac252c0bb2a224511424ec228668e0dca96c2544084374e22a6d204812be0a9140fca848d8e2049157db429b741f23ca848090d5f2b033993)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch382 : ClosedState 0 238 (0x10000001000040084000010000000000000000000000, 0x10410092491118410000000000000000000000000) :=
(br 157
(br 138
(k 7 11 0x8ab8dd0c00d6c87921bcc8971600d6ce14335bb10c430ce48653721cc8871607f21254b485c866b2a1482c170681a339227d6c955d9881a33322ecb4d30d353257ed3095520b110340d0bbb8b0519cb614a4c24eb190043a0490cb416024a3cea169869a9a607ed9c27f81bd72613fedc250b8b0f)
(br 128
(k 7 13 0x3a0b043cebf9f0366d9f03cda1bda00c5c55d4804321a1ecbc32160d97e4069a81e436d0df6a691a06cbe7c350d80be810f3afc1b51886af2417e685e012100ca65184d589a01bfeb19bce108fb475626dff6a78b6473686c1e2186f344721df8d20321d1af80a37a78ee8d472ed2a053b1a45b199d8160b9e479fc9f875311)
(br 140
(k 7 10 0x5194ec1fc64ec2c00a382e088742f17c93b194148480cbc21028586c38058691e6c4702c34141a9b4341e521945c1705c791617e49b4cced19399da6805471487647671347310817bcbdf405cc85b0b329d86b032937)
(k 8 12 0x218164a292fc1e0a0341e529b03c8e0d05ed02c0121148140d05dec3807f90894bf05014a466f3852da66a8f7c290e82effb42f05dea787b10c059c47292fd576e0963fdef2697be9460f10c8e4a10efe6c470794af80300c8664171081fb5d989483a1705928ee2505829b85221004740f0d1ac3617aae7676cd8a43d3419d6e0b573b03c21570bc8e362fd465e476b294f0a42380db86b0d83dbc8ece399deda353bc84365efa058ca0b990db0a239bc852a0f3b3709))))
(br 145
(br 166
(k 6 11 0x1eae07c9975a6498025214a4df49e1df69c5b407c9975a6320160203873e93c8451146646b0352ca32628cd80e868fe42cb5a9812590587949a8fa5f73)
(br 103
(k 7 12 0x5878be41aa8842ae25dbc6c5d2b8ba36762b8de36a61269b9e2f8b6334d2f3c51e5729b78527e1ef61a6b77b1900aa46b0b0d0044788d4a383da6a1c2c3386a2187d70ff7c050c335f91e0499eb8ae1b06ca24f95e8ec03924782401354d4f)
(br 121
(k 5 7 0xf85cec1b06cb451177b0373e2c8b9cd1c3f1ac365a3581a78513f43)
(k 8 14 0x190174601169a802111b00c84e61d8025102ea4065f0f0d4421b4339eb85d3b2390ca300a7e485a079445f947f2a547ee6fa6b945d6984a3b570ec3cd305c92955738cc89e30a6b95b4cc0364c3c3f110ec2e1f86e98c89b6b2b8e50d02c3ca6526a08a1dca423f83b0f4f1be873f9990e42169a8645f38b9fb9e61910c770e0bd5d3f2423888227fca5fd9d0bf363e8f63e0b2dcd61a288bc996e7e25816d65112819515b9f81e6b9b0030e7d219d0b6219f135f4163796f321b02c3ca22e0ffb1))))
(br 151
(br 138
(k 6 10 0xb24102c0b8f19ac43a02b2c5865112c82caeb88141ed30d190bb0d078481aca6a0153c5769868126537176714aae8b20d053b31)
(br 83
(k 5 8 0x761aa4d0c82076a40225213bd621d090b53e622a68c737765)
(br 171
(k 5 7 0x9416420c74cec0d92a410f93430349e1aa1b289e0853d5c361da6c3c0b3709)
(k 8 14 0x3476018ed0493430d60f1ff8210d27c08e6761622c34764359164121c4d60f294d8d60f9316414344d9342cbe93430232a76b58161e16575c4ec0b4992657094fe902c537f194be0b49a185f9b1dc141087806d60446442ef261a128433205048128f934f01e5d8b109ccc9e11cfbc3a69b29265baeb4cc4ef3c43068fe4306bde698d724d310eb86c38860d1cc43211af7be8861a86af88639da6661905fe65350d4d00c76772c4cad72685807ce994ec39cecd849b8651087fc0d3306e765194802421207d479221934f2f))))
(br 163
(k 8 13 0x171c411950e32a6b930d6620b0be9b28170c5046b0b2c928d8d6591ac341e085dcdc590cc42739d02e776d38f782e0b1d0b4e61fd9c7b6fc87fe020badc34b26276ba2880d810b035dc1a868628eb20a063762e03ffd365851941bb2c5828410bcc882176d45878bb350d40b0e7d194dce21f4d5dc84410584f069a887bc3a6510a1a649b97e9e62d6060cc04011d1741e1a06af6472d03c34953583c7534310094c410f0685fd0e8c51df42c879f8215702c3c2d1b02c2da36b4f09)
(k 6 9 0x216b030864f934d8946c018d806d60690d4414c92545c0061f4c84954302ece510e89a3e3608811713f097bd4dd3053b0354d00ca30e4f0501ae26d3bef)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch396 : ClosedState 0 238 (0x10000000000040084000010000000000000000000000, 0x10411092491118410000000000000000000000000) :=
(br 140
(br 134
(k 8 12 0x1496d581b361ce1a3205dec2d47ab1020b149940f157b6101501852a62ef60bb5d1c17f8c71597ff9d42d70d2f4d0ca0b614d82e50b5c34bc0102c47296102cd70d0b97f593623b081a5e570e168012932d58149941fe328a5bdec37c9bf740ab2a3b08650abd80a4b0a8d215170ca091fe99a38050094412031fe868b27b20ee97be82905d45a40f4b204b61728cb62d85c9b4082bd91fd42d05878d72f0d153f)
(br 129
(k 8 14 0x170a164cc3cecd63e8d8536506e32739d4d8338bcce762c77a6df55c2d1b8649b730fe2ce41939a887d9313efaca0b1b07453810586fed29b295b48561fee81d614389b2f37be8fc3c429ff43fdf1fc669f191f416b67616a7c313981e661b7d4702c2619f38fa4d9d0fc9a7d8f27c16204ccbc3319870d3b46f178585eca1f9bc892f9d37150043a0b1b4341d9ec8e3a1ecccb432c586a68879729958ae7e73bcca610e665e02004ec330f0cd1d84019f7d29)
(br 109
(k 7 12 0xa628ae86e260341e17331086617253b0ae7d21189ac0c3b05e004fc5e67bb16238bc84531b07e2fdd1d8066e47314b056a6178da993310899331097f6740f0a203210da98a657de164021659c5ec2661f59c5f4bbad20362b5902e04a2ba03e6c560793b327607a8b48d60616c1b1e5783c3f0d331315)
(br 119
(k 7 10 0x30b02c0702af02d2c02ce414360342d2c7b4f8da2b12e57161a06ca3280d65af03ff217b1fc32cf8df365239a5859d806194ec0203af07f5201a306c159f83ac22d3b06442a20d8ca5606f6d24682f8d0080e7c012d03201030d03c8f0d09a32761793a5b6f370b15)
(k 7 12 0x161c898068dc050ebddd9586ed6060dc0c6c650275e313b19564370b4b04b3a3dc087b1d0b6902c30a3416760a49a040c0f13150ec17108a83e39a39c752170a65a42d210964078980c540301a7e32088fea5a56c8f29876108281d8f69670fa1715349784c1d87feaf0a908573b17296151)))))
(br 152
(br 134
(br 138
(k 6 10 0x2195e95a32bc4fddda040c049968c1e26525d8814aaec24cb46459dc7c773287a585bbb2542d89dd9325143a301346288050dbe3283417625b0f15)
(br 146
(k 7 10 0x15056646b57898520604cbd032926cee0161f90f53691dca6b71507f84a5ba6c24652fbb817211acee32d7d189a396e059a42b829b09fbbd307aca5bc0b8eeca13f77a06058d9493add1dd94c926b96c5a4c9065774fd96ef4a696008099912d88a6365b152f)
(k 8 13 0xe8082c5f69b17852c202da704308bc01c10300b0f0f94c4f580ab08be25340747fb56098be84ab04e87bc2ac172f3794818af458184c1202e8c422b13d69e0825e0853c1a2c9043ca40cab00f27fb79dca6f637865a32ca98081f1255a2477075bc06f629bbdae037ad2fa043a30f83ca40d90e8c0fc95f64a8b733d61e2b120f83c4307d46330d29031bc06530373453218349f4625d5f63e8749fe72de8dfde3e82c3aa61e1efd477276f512ef0f21c9ae5531f695f)))
(br 138
(k 7 10 0xc9434a886a62a8203ca45e87a540f5315090248510d44131eda10c76a2518490a57a085bbb094b14d2a51048a988c209104b696208249f02ad8a8121d81e12ca2c9ba82960ed6c0087848a99942532845bc1f30027ba11ef061c7b33472a3a102afe22c262188740d2783d2c3383e14b66165024c25b158f8b)
(k 8 14 0x3e0ddb63c4f19c30f797be9d2534ede8dc0f837bd621d5f17c6e0fd889e37dd10cf63b160793c4f43de8ddb4cc5f1b88ea32d0581e004cdbb46fa26c3c2ff7994ec6e255760fd89f3dedd32a98f8d8167d16ea69d370bd7dcc7729862a20a036140f0ee54a68206a8c240d2f904419517d0e120cb0a0969184af51158f6d013d64f0890ae227e14121b9562f4d024829fcf3a42944131e02ef69a049453d8420a5a99089a519b8a30d5f7313)))
(br 128
(k 7 10 0x2081b7d092997da40a1d821410d17c0c412f90e0d86534430041a4d334f0969390340d06f44870bdf54da426db81a560a02e2a714f0357c4b3b455f453054961a56066a2580a2a0c52c11153b0562a0cb483b1101ada883b03272af0d4b033ba1569410190103c3454004e4cc5b19690343e5b4a83d2c242ec540c02abc340d0f4b353f)
(br 108
(br 138
(k 6 10 0xdd2c2a621d9a4692e8154437092b01b1e03c7643710b4e48f37df8b03121949d80c1c90e3da5b403d2c435115fea372b69005d196dfd0e4fd00dafa32e8bf42d0f6010f0bdf1535)
(k 8 11 0x2ce6be1cc6c5b218e60ff239c84b485b1ac6647ada68160486c382a73054357ce44c851590a9a44c38289605816270a0581a26be258be2a1cc33da39a9826658f1cd7da424dc0d4481a060b41bc623b759c7b0b690150d218182b12519cc6b9786b4af80d0161a56d2348d21a04c34162b120682ca15f035c44338843d71202c34ac0e1c0284c064201a18265f058bd2c05809536216ee88e6f1d690a41907fedc736716cbc0cb9af8fe2f0b153735))
(k 6 9 0x270a5f0435d0d8e5a4150bc8e4db7b49b848af148189b12158282602d940343290040adf136c4325b153735)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch410 : ClosedState 0 238 (0x10000000100042004000010000000000000000000000, 0x10410092491198410000000000000000000000000) :=
(br 134
(k 8 13 0xb730a6023a149a426ae01b76af079480d2905890d6121f847099b31dbc3c4f06c28bb0fdad5e3f91bcaf47f531c7e1e262382aa3834fef47a8aa011fc9f94e4d2785cd82a834fc163f92b05547069f82e0400d89251a16ea51e6414542bc568c05590539b59c711f69b2b0bcb30e185ec12aa4bc02acb0a3be83eb08bdec2f474d26c8976a683e5482aca78d83f6f02cc6075353c554715134fae60fcde1edd01f46411f4551c154f010036604e24cd012f0d4b)
(br 144
(br 155
(k 7 12 0x6323ac854c91d8c6471df580623acdec380ea9bd87f1f0e9d93e8d549851c445501429537b01166bd8e87c2e761cd551a8e9a7595e9b02e78177a47a983e1d3b26c0a890740b7a2a37894820e0b814a60ade81a783a0b019cc291537)
(br 147
(k 7 9 0xa476149ac242eccca44588475ac5c2ec5cae2ecde5ca42093f6da33f44a07fe6e531627a1c85ac044bdebbc4bde88592d603724a4142100614215b22c5b9910ca8425e8e87329016b19ebd992f62c0dc90515)
(k 8 12 0x12798ca6d23584866210442b2a39885acec0421911084320273293b0ed2a324edbc3b1dcdca4631ccec6f322b0a35916764a324eb8b57324218929358531f80a541d00b78942786c68af0d39a49d8761fb9876428b18c8f322a0a318dc010d004220e98c1a0a9b8ce481d110748e2b325482c6105809082a9dd1a1a3a089bc7c4a2bd2a763727834062c0d268440137734b)))
(br 104
(k 7 12 0xab025b20d9a66c64ab2ae3c01c58cde80e0a406321a00c540e8c84b99b9b21930c3826254171b45d88191e05e2c641c0181665160151c3e36b29e79864156adfc0b016a45544894732c82c6f98fec212a0a3e13254948f05406ff0a33ee2240a15eb2c5be8f55e4f888916417648961872b)
(br 119
(k 8 13 0x12c3603034e67612c778e258edbf0c34ab91a0b1b036ee8d4b0a75629cd8328f9f066190b613b110d229570e452060587ce61986434ec5186462731f1cd546c2403ca40eae12b32722b6903472290fd5c0c05949bc66058c9ccec040b1d9ea0602c6c76298bd5cb1030ac067c1354dcd541d93e43bc90e476038b0ecac3414136f4224d8bf211016f53c6e2f4344a95844ec6ecff8f13f1e0140484661d8cc384da7f580605f51b8aa0c9784f902cd80b3e77da04a341ba3464e6aa1d83c6e19a785ce815bd864743b9f6115)
(br 129
(k 8 12 0x6916c5464157345817193981e0d1321e2a665207e2c172d81a2b478f03c0f571b83e76320b916079486998ae0f91cedcc4c6f0ef25321d8e457297306f0d393d41e53571bc0d8d3b8b14c76560a2d85e173302e0ace0560a5b8f398155b192acc20ca24bccc7457016661e198665ed602c2f162b050102e7318cc82a6b14b68023eb095a381816171542e2620a7c3b1705c4c5500c5c151c1d93c6fda4695e1c1d91c3fa8d0ed5d844f8895cb273531f1b)
(k 7 12 0xc3600c74262a06c066e0d00cc21f1225888062e02d4ca946ee80b81a98061ef60d0514c56010380195359d830c59d878560b9d9288e0ec6e4f01310945301210311994a34044b16960b91712109166602458cc544c05888228d02625896116422ef1604c4a2e0e82c454c6c612789e472f0841b07c5c48d6951507f53439082e6b31010341))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch418 : ClosedState 0 238 (0x10000001000042004000010000000000000000000000, 0x10410192491198410000000000000000000000000) :=
(br 143
(br 169
(k 7 13 0x680c210f8877e021d81a435faec3fd69a1087cc6365779e0180726fc1087f3cbf29e0d4340101c381f0d01a792e9b7a33f64435f8763f9200c4a2a29abdd9f83b0b1ec16a91d0ec163e28a48ae511d808881b54c08ec120daec0c2100eec3e0214924090a47ff1aaa6e0180d5101f18510d01de843511480802033b71)
(br 157
(k 6 9 0x1d93c110d3195a113182263199915a7e1173325761fc9088e0d0defc0d21318aa0dd56fc4f63e1004c60d0c71a4966aadd9a8b25576803ed4d088aa67807da11e14f204aa6ebd1b)
(k 7 11 0x1d8fe6c1db24fc0d1661c9e4ded03402af07f3023b71b70b41a590166e111f935cdac352b8e606bacd5347b4c9da57c9108d61c211aa79322198c779221144d5c7bc350fc22e61acb8b7731088981289a868060380efc1b111847c010580c853c10b261c034f324441ff80dc58c40842736bc902e4f811b5315e312a912c90db842c70aec3e6a0302033729)))
(br 129
(k 7 12 0x5788ed61baec1b8f82a8f2a13e8c631d0dc379b1d8f8e68ed6960a55e2a4d9a42a3b1b4110681aa33b31e494ab82a6e07cd46214b689ae6d70a07792d61acecdc0c0de6c2785948ee144f5788e379b0b2a38b3b1f1b)
(br 138
(k 7 13 0x345765dc0a6404dca443095ada46b1cc0c9cca444df0a7610c762e1acec86de1a53c1a22ce63e7643115115c311b52a6b5dc58b8372ed5c8b0deedc4a41721a881bd1aee2c02efcc4e6dad6020639864b58f8371f2381f370691daeec04de1acec01370323e9e35abce61a47114b254d64aa8873474b2ed2a6b031469e4c9ccdc73472515)
(br 137
(k 7 11 0x3731c6cc8a81bc0808ee011d29034014f01a3e0053c773c00a797a89c25118c5120a78e8cf63278f8d8c61845c2f15370a312708a8f6029e4a384944f1d24c5ddb944844f05cdc0dbb29010302c0fd7080ca2148080d511f0014f2994c28614f256f)
(k 7 12 0x1b12f0c0cc329a062e0d83bd60963c47129986c329a1086c1beb06fb53c5415149443113d0e429610cd6da278d6718721030103e3b51145521d0f8d89e1f238052c446f4284f010aa2b0a0b4743e01516922459172143a19841a36706f463a4a2a361285ade26474372791c94541d06c482be350c8f7ecd0526e4fa31bc162d069080b291f014b35)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch425 : ClosedState 0 238 (0x10000000000042004000010000000000000000000000, 0x10411192491198410000000000000000000000000) :=
(br 152
(br 134
(br 138
(k 6 8 0x6f071b41ebb1305d446b07805766f4b0a27a8990e8c2912dd89bc90a7ac558993fc3c54072180e5109b68578a89d184a06898c2538c8edd81a1d0fa1)
(k 8 11 0x29b78de53093d47a93fc3e247729817d8bc1f61290135621b0a6c4f58470109b533780b485e0ed5c483a0a9bd1c09dd44be8c20161e53130f7a0698ca612886023ba6ca62a31b783842298e90c6f4db1b48a2250521210ca63463611304a1d0f2191cf3631b895f04c96074aa059791c54940986e256f5e0030203ff1301c9b70948d3082c4e24a4ab1794d7a01f64717d38e719003ce5e0b9ee03569a1f99b37))
(br 138
(k 8 13 0x3d4407948486137068ec4423848230a335478211c9311830a74832f3c909731826f08c28860b9da88853b15e261e12da2184a2a218861f4100cdf0a02018b9920ffc730a2043ff71096ec1f07e4ad8283e0f9b429a38502962290f05567e87ec8f52983c16ec244312584172ec86028202848de0902c2d08b6550087473851852704288e80f014b1b2025137828770a49118b)
(br 137
(k 8 13 0x4581bf30bec3342dd30917823983473034f642a622ca2860d11686c2004a20a6086e6c4aa7d69a42b741a3767d520861404c2a6fa0ef16514321435c41304c4aa605a18250ee084a1f6f16c3a2a098743f12c6042271a770598201031bc036e1abe256dca64da04a5163b96e5bc0ce80a25018ffcc936ca8152153204ee148140e2c1f616f02774d8050a90a9c28ee22cbf206535f2f37)
(br 135
(k 8 13 0x1e116e811090d1b2b79d3728c57a6ec51a0b9488b18c24397c3b617b068c26e0dc6911ab6327c5e225c4be23888deac110a4dd863c374a8371ffa550411850522237092897ccdb41d90ca69a710b7299d299b89a110de74118f0166ec25385044e24d51182a771274a66ec62387c53a3cf98c0081a951a1abe425b8b6170f91c63078efa4247a8edc44b3795288be1126d2c2aa6363058c47982a153852f4e31da984a683b2debd36126e064772980eade66b97e08042a0691c76531b81e3b39095f73)
(k 7 12 0x6d398786f1f23a586d47192e66d0f0307622370a4c40f2f935cc0f0ec440fbd1bb6c289b2996e141fe52a761da98f8d829c5a8847813786ee61dbad7a370881a630f844c47d26b9e48221651d8c3b2054c6e3e36648a63b26ca7d69a7a836a60f7d077925311364a6468041f640836a65e55378b0905)))))
(br 128
(k 8 11 0xd81f12c368f2a23ad9c8514b01863a9a89042b63b70714c361886c532b0913d8e7103f91dca94cad8c1415258144b4112a6b07a583b2b050914d0e04814c43b078ca3c0f2180c76da03c76e3161d95a89f81b28f78a221d4ca3de18c6c53318a958a663034af0f0554deb9a059540f011d18c4d27dfd4db8281eef18c010d2b0240d02c3c14668681ae138aec3c6f4301b74b35)
(br 156
(br 92
(k 7 12 0x23be88f2a0f8d8dc9d31d4c3da9a68269c87d4cc656008028e6e0a0158c1dc282439530158cac14ce425346311c1f23ca936af8b093713182515b4298c0083ec016f5f0714463f49822192c6d3bf7ed852141cf4f38d6370155f7e6127e268fcbf078fc5331959c4141f05226020d8484a2a07e57671649020b29053735)
(k 8 12 0xf0a0d8ac24be0dc4c852f838fc5fa0987ea22a81c7f0a0684ef8713b48b61371303c6e514281abe0e42944fdb41b056b20d050de470c866210cd88183927e389605711b82e052b2d1c46e1b814ac344c15036240d4b1641a0a6a18885820501464c10ce3807d9bc1482e34f0743e2ca580c1f895f0940642814260c9283ecdc4382819469ec141fe1486c960507d806056f2b0763))
(br 108
(br 138
(k 7 11 0xa09a352c370306e3b2b0dc06089db680b032587b0b24804eccc692580cc41df99fdce14238267623a59c8268516d2a39a3a59b916069c81a5679b9828480eef85fa562181a76036d02fbe17e9b4cc8502988fef37351)
(br 146
(k 7 11 0xa712e54030695e2da5b9af805909b437420d83f61455034e6be578068d4b5b2bc06c683ecaac71642807160943abe12b18170a0fb00d1a068757c79a3c2e14bc1c254e4d61b1306c01c583ecaa1c83c069562c561b39e69782946310a80573694709)
(k 7 11 0x4a806b68e1d94dba43b18e68e05486be1b51c6d048698e1c0c0691d6c06a1af9d6198671d8d2c4c010994405a1834c6960357cc6060e158d78f18c64443d91c240493f4e71e9a28822076301a2606bd84c3828220e484da1b5f06c6d0db0a886d5f0161eb602c458e2c0d0e81d6d0063a2524adc591a615110f1a49630789)))
(k 6 10 0x18e56158282204416de0e15b480db87aca6227095829c8075f014250d8058d6f072b04c8b0511891cc02c68941c1b3504811130483fc026a51ae68e0261205735537)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch438 : ClosedState 0 238 (0x10000000000040006000010000000000000000000000, 0x10410092493198410000000000000000000000000) :=
(br 157
(br 140
(k 8 13 0xa202058ec1b551544f8d510712a8e1991c3c311a884631d9321e6652123a2a8aa92188cc3602960a51cb2004a4840c4b0cc968e3b8ed5a8105a480b3b950d8020b2a866765207ed025b0a4d40e1419c483a1482ccc0f0d4363f9670922564290cc6bbe0fe7bc149aa2c6ddc350846a4ff0326c7e9314a88636702cc6373306a5a19b086635a947815d22c5b16cac07c58dd28497f2f436ae06adc789a268561a0ff21c760d2f034fccc1fd59ea0f9b0521a4f2f3513)
(br 144
(k 7 11 0xd9268601c6d2428926de1b4303c1987b781e23b5948489224a889e521b071d0a499267841dc686e1792de4dabc526b0a3586c3f17a42e4b59483a8507f2035e6a06219f4472186d340b1100b372f93c041b97ead7e2797e868c7d279794250e6a8ca1bf4d350bb57430dc875e28cd4438b6b3f25)
(br 152
(k 8 12 0xcc3c1b2f83a2f92c4840928a6ac3792db9b9a8294315a4c8d68c8b1143253f06ce10db792a14cc72aa2288eca4531b1d0993b289480bd906e17c2df0a1d8964982c6dbc3b29a8a48384eddabcec1e0fcbe3ff07746393183e74bd1f87fe12a999cc8def501d0a760f09e5fab13d863c30a6a1ccdb4ab1789e87bd2f857d0d19f9a82f4bc0ff2f5bd0cc6f54fd8bebd531b13)
(k 7 11 0x3484c6a1a84e240981d3c5d03e386ae21a8aa0e560385aba6f6e0ac3780db821979c89a58260994ce463087b4be53b76904c4a22dc55e76124ec02d5e66ba4900868ba25474b3f93))))
(br 145
(br 129
(k 8 13 0x6a526643238632905926dd471b06a31172dcae364305783ca4d7bdba3147030ae149a99c5c371cabc955705f29570f33130ae96289264daba5ca91c372cc3caede1a832315703017a6b32cc7326199f6dc9517c23de05cecc4b733eeab8d8f839030d472370ac72373324c0f29472d088b71482c395bd3833ba661aba0b46f23abc08de08aed2966599688e36b7ab87857188d4a486470134c0f57031d)
(br 150
(k 6 10 0x2b0852a8b00fbd033503c4d2f9981eda17e540b30ce9081e6a26ae0dc4cbb6e0340b0f5db3)
(br 122
(k 7 13 0xae004a4a21b08442949244a32078a4a25fd9d0516d3304a5dc9248c81637c20d9c425cf2981c0b5d086a26b3fa71740e369acfc742b948ded6058177e611b31b300b211581636a654804290d9682c9f6615b9c1db3002421981d332d25530763eac1d9164ace2884231011294866250b61d3)
(br 101
(k 6 9 0x1078d35b808d85b8fc041d4401fa3e670a5c231010e83819525b81ae839930c63733b70dcbd1bce8d421535713)
(k 8 14 0x1c3766068860f6e0e8d41f07042a60f135701d94e9acd6f0a11c76420fe543f0de04a41d2c19db89b3503fe42ae26084d63315e98566b3f2517c992982d022bd3057328107057326a361b81b399304c130dc9db801a1806e36e1284206d638942afe10e8be4f311bb3d12dc21836a76f265393ca727988060f084a4363ba78e1ba4c073590edc4d0a4d45f0701cd67f6604d34531aaf84201f4e426a0789de89b3537576f01)))))
(br 140
(k 7 13 0x811d9744d06c428b1a969281b198d4b40e0d130846a2c98e380b0701c138b330bb1871cfcaa6393cbc1cc48b18ea60e131b061131280cbc8e422bc4cd40401cce2c8b1b01cc4032101b2485a341cb24581c78066b1206ea51a0fc051a610713c38d4e421b45a988b67612d2511)
(br 144
(k 7 11 0x174a32692886de1ac6c425903b32af0b56e8d0c6ecdf2686022ec4831129f80ed48da2c0d0e8c8c57444b708f92bb21802472157043366e0f974063193ca429108c51dac290a53a448ec5802421e24c4f239480837278091cc49be11b09)
(br 152
(k 8 14 0x6a8d0d4a443250d8987e0a6ee81211313e260fc68a6370b0704237070d41f210d89e1b787e055a3af350d8532f3d437816f2113099b72880f3c1b07d8e25e0f9f92a40adca4531bbb17c7e21998529d6ec589e3f1b9889e37210523fbb709a86dbc1c045ee4821bb6486c55268529e19af808a6d9218294f31e48e838dc4c8f8526a14998be338043e9e372118dde1bee8d898333900734d600d191c531b8f9f8481a314583e122511)
(k 7 12 0xd0126e89071121a1c808980d80898314f638ac1c4f35b707622e9dbadf1a218481a3b0b03a1217d0fba6301b7034c61d8028612a6612010d3913001072b0630717d0c06dcd401024028e1249501073b10e9d334781232350d3f93))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch451 : ClosedState 0 238 (0x10000000000040004000010000000000000000000000, 0x1041009249319a410000000000000000000000000) :=
(br 145
(br 97
(br 119
(br 156
(k 6 10 0x146d09334ba5394f56dd630100af66e809081205f762288247e52638240cba026204c5407d8c45d018a80814391b814375709190543f0500a565f0973)
(k 8 13 0x158dc018fc3f31010da733f110ec3529090be6a2b660e43f510907ea277050a802029f839096385115d8828ba95018a97c08221a8ac2477018a8f60a8c4078c0ca3eac3fb331e6e9c188089b8b0cdb46a2b0914502533b828562d0dc1fb77018a97948511d888062a648a2778b062a6560b5ba61dca626298352977264a6262a3b826a60a19934fa3705e664d0bdf57a23889489b1cd886a73dd1b7bc39148a898320eac4cc62735f0957))
(br 131
(k 7 12 0xdc561b8aedcb726d6e6f2a1b8a701b78b02a47a1ce7043b19866879593016761da6ca457a618866324d63862737d01d73ed4e866198cb19b8af029b7b50e9d2bc0ac6576e121587189224e30e0a9b8165782056173605604565fa66a0252c090e6120b89290167b016b0134e3e9c7bc1f1c404c419a6816227d0f622e23a76062024ded3e8990171b7b3)
(br 135
(k 7 12 0x1b8fc77b88fe1f047b2d9366eae6a448dc213902a73260e8021d5890abaf88eb12a8a905c64df22b88b4a8c9bb791c758c5b007fdec0fd191d170150f2915dbc0f030deae63a70ae1fba28c3ec4cc7b2dc33399b55dbc06b11f15cb16e854cc5654b98c6a3354709)
(br 129
(k 8 12 0xcd01ff952541e060cb7ad99ab1432a40ffac4645c2f33c05e68a3a65f2a26d6f9e668a62bd32f03cfca41702c3c0c4302c141ede6616286966e81f60b0ae521cc98af6e2e03cb7af1c99a181818998d654930aedec419188165bd79760fe98999482808930f0b40247d4948ae295ba4d2c0c46b4e52b70c64c0c0c4e4ae15e997adc3593054700b622dd44b10c43fe972a2892d1c2b83d2c1de9a88ae8149adc15bc399c8ef18abaf92a57abdb8310cdb8326d3993031f)
(k 7 13 0x12c0a0092544144de3af65997c4f353041d15a5075ec0c60a58142cd302805a5b799a7b035f12ca2074933598c382e6f7b0a81d984b9922c15cd3d8182a712fa89a809081a8e858631aa58088e1a80a88354717cc666944d4040d0c318082e4703004f65f3181751351f16247350559)))))
(br 144
(k 8 12 0x867301c7b23ae8761b35908d61b43062ba0bfaef6421fa1b78080301219744327838b89e2ac284f550ce9e5b80d7c0484073586c942504a1b671f80a18a88639ae886632783c484a1f975ec21d294c5a3f01064621b0fc94472b4ed76a40dbd8297b5d06d0c2c449509b47574aa59bc3b5bae8ba05d3e54155bd781808af55e14ba0b91e541aa3d7948571bc5419a78fcbe748f2997aae160cc54535eabc99c6a91ed535e0fccc2c8b17290f09)
(br 152
(k 8 13 0xe1c46e1b9c654a626c62a416140aa78dc379089af8de89002032102d0c474393c4ef42166e04de184a536266e14c541389608057cd421a5814bd1545e779d4997c3c0a83cdcbe110660a0b8792f344b548cc2f632a40a540a5489886314b24c3d1c170540211470458c00a3cb8ecbd08a197a4caf625361e520290c43b13bd7b0215064e60590cd4da1ede05d4c64a9a782e0b86beaf6fa02c3ef4335f0309)
(br 140
(k 7 12 0x2507b02ea602ce0059c52c2422551094c71b8ac058c0b053012921350aa0a1dd5456142899804e6429745451174545d264e46f23a88ba2b3ace478c48b390c4564c2b1745406161cd1d2e3b0782ea6009555219bd85eac4d00b082a0f9b2909)
(br 128
(k 6 10 0x29837a210cd4fc43a8824be00b18210de396cc6092fa9db81329af9448f10cc4532680c532d330939)
(k 8 13 0x1520b070ddcc391581609370116d0a1d90c2e9be74dc375309012060b8160ff05f3c1c024dc65cc06d9ca20ff07fe9528e78b121398de32260c4e60b8ccaa2d7405218480b1db80726f6b1c5321d8cac075f18dc43daf9ba6321838e63dc589818a3889341126b9849c8222b2f944078b890076301d7e54a60386f5b138b0645a4d032de4717b9849b88f398990c39a1a88aaa93d8c4e70a23c440ffb9849f86ed1af8e22b87012ce28dfc2c265f0069cdc53052fea737218860b0f3f35c1))))))
(br 129
(br 144
(k 7 11 0x54622e83c34c6188853c154082cdc13c6e624f94c862318a9af08119518dac47084d69e622798c2c570228e639518dac572414a2c146e0587c484273318621910a7827c8283c35dc3311a5d016705adc019343)
(k 8 13 0x731317e2447379b87e054860e02cac147e39899c89b0b02c5f02130cd7cdf048b0e4ac3f352c403814646a1a0390c0a3501630fc531aa6b9db8634b9580d31958846243390166a21004c44a838146bea00a185f009a87dbc983221a682a0f98f24429e30be8c6be4d9b90e613186ee67a90c29772107fe0a48e6302034a5df249b4a936520c95502df160a0f81ab6731dc23de94fd4844ce929811310cc3984bb11ce41e118f3f07c421ba18ab4f3eaf46e0f82a1e7f924ba640f3f01e164329bb3557))
(br 125
(k 6 9 0x39c11cd442139b18983b852341601633051257304036ea20e144510137ab86f37c1182e36e02e1d6f126a0064c55008280193150166b1211b3)
(k 8 11 0x366a2d898c6ba699adc65b85002318166a2aba0d7045b15130d017822d8e60a8c85e9894b3002c644d985ae8448c8588bd322f056c4cec1a86f4c570342ba60ac10d4943559ae81b2d8a86b8226aa167121aacc0574551d8aaee0a28d5e022f888b7f518ebe244c845b1a81551d309ebe51930fcbe0ffc14990989e4aa9a88aab83b05616fedd85035442dee9166e575f374553735c12bc0101a34c4890b2dcc206b46271a02b0402890b07d85f152df1d1211cf6307))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch466 : ClosedState 0 238 (0x401000080040004000010000000000000000000000, 0x10010410010491118410000000000000000000000000) :=
(br 162
(br 42
(k 8 11 0x708a767a228d8b207ddd2e0bcdfe2fd9d1a476078f45faa60373d2ebe0a4b82fd5f03c054bb3d74128ec5fa7b3a1dc1400828ecf437db82304c10b9292a522c83415cfda2642902caf682e12b781401c1970044a0547d85fb0e4b81440828bf54f4c2a836032e09502165504133e50e809ee3940e01170a4821bce33da05802825500e661abe4a82a071fd83f90df68550720cb8822fd5393)
(br 68
(k 6 10 0x176105954e65598461e56b8097c528386b462f0d44905018700e091d0b86a820b9545d0386c0a3a1fd0d4e652534d1aec2737d)
(br 55
(k 6 12 0x1647d5b38c1b010f4ec2c251705cb21cd350eaa92128ba0a8283c5fa0aba62b2a06cd34631058240a171a79e2a0e3a2540197e50c97c931dc385a2f7d41)
(k 8 13 0x661dd3071f43b355d02caaed012557734ae8324d43e982813931f49476068ded206a68de920a7a02b1c05ed00a7b3a0aa1a490517e82fd134520ded939501655930b58c6c254c81d2aa680e920a2a96412521e0786c3b3d0240e3a014b4092cbe81e1d9e87a153b8286e181206c041c073b86948361485f7305cf06c6f07976907a5d1d8142cc15b0ec05691742405071d014070f18e2995038174c695d0ec55053d0d4d0020b8501c943bae90e0eaa0db4d6524194381e639e88a090ec046e4c450a4558fa682bfd))))
(br 92
(k 7 10 0x3964e47622804010f40e77cfda128ec012a964e47af482d980fd0521b1a2ad5afc0d2aee869148681a0aaaa48caf8ca3b038aa2f915478b280b4855ab0ff4fe00597c70c22b0d6b1a3397c075c30ead64ab2d0cb560255afd6b1a92fa0744a163c43216ce04c4a55190742d6c015255402a48cc343b218ba051a8a8ebd8495512a72050d5f4d)
(br 134
(k 7 10 0xed0017ded93a1082fa5e05fb268728441035269d0ebe14a780e0106bee782f91821b8601e1c9e50af9f5243b41d10b206954541415290de1705c3b760e0b8745433404bc32a10d934d)
(br 155
(k 6 8 0x1ea2c29090291da7b1916652a879689a7d0aa9a4fb0744124aac98aa7f21cb54f2fe78b58c1c87029f42d6359)
(br 169
(k 7 10 0x61806076917c2487f6a5c2f8041cb272068b531a4c35a4a50ca4b8e887253b88b50b8c46933394f1a4696198be9685b4c8b78fa62fc981e07970a2012f96ac1550f0741ce49324d8e63cbe981200ac8f6010739330955d80e159dc702ab7dba6037b64c0797194d)
(br 85
(k 8 14 0x2a3a0e590e42f1509428a0404741cb21ed0e5fa13840581d117893a10ed6a0521c07773c35a459c30540e591bc3783964145939d11783903b18bf279e522c8148ad18a7c71bc06720394809673c4f4397a08c67118d3cb31fd85f4b421818aa0e590685905699c5fc7102ec1ed38c3979da76828be219a40cb2722c8820ee3a261807634994801072c82a3a2ea85ba1ad2699645380ad41c2addb4c55073c1cb19a69e37ecc7f617d2d4c263712d99)
(k 8 13 0xc7768619495dc251048602d23b02c82430160a05905c4360405da74c8606106ec2f904345f128c60376128048302861e07974012f9c882c663976817dd35907d17f68282e591f5074c541705c740b1a404345922634161a5761a389680a0838be249050cd3150830a5b0b8c686060283c9ec71a482e20283d7c3401fa010d6910d12678a8be40dc308701cf17a08380e0500c0e72970364c03855155bedd34d19)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch476 : ClosedState 0 238 (0x401000000040004000010000000000000000000000, 0x10010410090491118410000000000000000000000000) :=
(br 115
(br 162
(k 8 11 0xf8d8f4975d69041531ec02c2ae14cc2ae30be9e8993a530b4fa4d0cb0a147306af8283d20a69ea0df13e812410941d42ad87a85208fe48520cbfbf687d672da1481009f42482a6519643d2d0b60f29bd87afe9a0f4823fd11c7bae048f5fdf5874c17399027b0080a67e98827a321a034141f069eaf91a2cbd8045e2ae345961034075df42c8f4821e028f5ec8e01814053d0d4d35)
(br 134
(k 7 13 0x1454060199e0f46684340d07a1a32e6018e50d3d575f042298025d0f238a90c74471f07a472990c54062e03caecf295781473a847a325097f6806051eaf86a681501cc81a0a0a80d090f292bd360194aba78023d41564051e802961e3449a2f399e8614d3b4becc61d31533da22cb98183613012029657818013093d5fe5f3d577d)
(br 144
(k 6 11 0x3cbad30e62c0f0a8861e814372464e61c81421574f05401691d82a3b3104a3b571cc5869bf95c045a0374cbc84e6fa0795d162843464573139af8690d0855c0f5d71)
(k 8 12 0x3e66af160be3e7d571b0e702155d6903605b9af829161e818428b0f10404a79c41e9053cfb3a0247afa4f611f54c855c851f56dcc4c00cbd4c0963842169cd1c5b2086f680d28ad8427a0f834242119a0f3833090cc42735b20a98362100caea60d87b0a684240857b4573d454333987ce8199ccbd641984808825aa6108c4b20306c3c0f151562f1fe88e3da157617dd3))))
(br 121
(br 134
(br 159
(k 6 8 0x20e151eafa631f5cc14078f8fa4a39a49e84f1fda54068872a9a0f9388294f03a0d1510c0537b40a81fe7a82f1b844301cfb3)
(k 8 13 0x9b786c0a92d98af078981237a605854122390c1a029603c010aa9929e826012c8921a0f41fc21b4d17cfa4d730509443159f44c03454250f130c6560f2c8de98523192d983e090981b1a55128860d014b06c63253d134550f12473008e8e6faf64f1cd8c1553634522aa48682dd8261e928276a1d8f40d13c1b7696022590a0f290d848521e928470112a58afd313151f42b3eeb8fb86069cc1ed595a48557b278353416a41e92c3b2193cfa022a8760f218ea68a886630717c9a7d73bf))
(br 135
(k 7 11 0x72060a3da9a710f012412f0330cca8185420998643d374c299f4e2424a8f55dbea98dab90a4d0027b857d73076058511c1a06f688e4286c388ec2096ed5e0500b76af17ea9e981207ce8957aaec261cbb6101fe079d8135ebb53572b)
(br 140
(k 8 15 0xc60681b4201bf80a00a398c290dcf870743606c740a0f1919884e60e83c73537f084e68e0486a6815850052c42a56651644804840c44818d8033100c84360a9e108e7da084bce73a00866212f27c3831109e9040f8d848013d735303fd3f9781e9a085fc8eaec2fa1f5ec8e0d0fa42907dd1c850ded0750a24852057b0f154851e80a380514848f50a1b0e42852053f8783d7d476100bd2429065c1b018944d0547d836059307a4a03125523edd828bf54cab128aa249544b52fe1284b7612d48c87fbb87632b)
(br 137
(k 7 14 0x159cc2528908de28a4896ec361c4fae61e0d32a2901808150a0d20a4200c04a2853d096ec3e929246d4c1b0f7b0170a0da48740e8c806628b17dcc050c1f07f8cb5410420624828a4053c468075c28c680d340100614015f2900ca2921a0c8b453e7862190dab9cd7c7f2bc380acf125c6fe2d4f0644a61987cabe618542e05872b63)
(k 7 11 0x2155cc4291e958571f1b0612998cacf41b5100c1a2c80c4fc93103eb2360c81a6317d801470698f245db787abf3183fdec0d034c6520691d3654ac2414d1034bc02998653400a5815c48b09b3)))))
(br 109
(br 157
(k 7 12 0x703c7ad31334d74058041c0fd30ae0eb31345fa71666098c613428578b4918c741cba3203b291d428382d635d007eba662598850b0763b1a149bc041cf50b4474d3e8fe74c8410a9f4601ac8342580d3c073c4b09825a306965f412ddafab89e2e895f4bc3d0185500daa58df4fd34d3501c13319e90a130fe41a63d32b)
(br 145
(k 7 15 0xcc5d190120106e78c7d32f043a69a062d4018a4366f972180e782e27809781a434d0700e664281cc4095a8dac8863318dc4132eda83103098b9682604d3c63218edc4be022146f490709da83610898b84213890434a819883e3612ae0496b0e0b804531306c3e12ae0d8a42e01d32b)
(k 7 13 0x2d243e0e130ba1a2d0987651098380e0355c5626de26c5a1307c7c30d40c955241c29ab89da85743698c62655d0cd421ab8ac4c31ca83672af1d89e63291272a18e646c0f1d94dd88615b1e38860d14c86ae278ad8dbc1c04084763e1d035bb2918e54631b01070ac4329ab898210f2bd98484fd301a0fd34d89)))
(br 145
(br 97
(k 8 13 0x4c062180d742e8096cbe63006140903a142603818123180aec599849430063e1213052054ce78beaf0a5998c38e8b3e1d74645901443028e91c2bca9bc063e121480c570969c296601c398d74c4288084cf612ca2030107c3af766169c50ec60c87a4701850656cbe42268b6fa5f7305d2496c5d87053d15e29571e81d0fb78297424193e803eee743c28aa01214ba3205c3b18523d028de03075f2b)
(k 7 11 0x4210a174c264584ab8172142863016085d7426578ba3231090300ad32ba64640918d92ba623e935cc552545d672880908a8be4f17cb34ff50422a1753004a28602c020ff0073d8c1c072f80b0a14f4c1f570902c07048c8045772af87f0187632b))
(k 7 12 0x2180e4301174c6039d83c0143156080f151d81c860a0ac34570117848775790851bb02838bb353b0d40e862b8ae623b90c8421aed5c43cf3517662772b09290ecaa009087663070540e86921086a053b2241c5f04d6c0d1541b426a2a3b8425d078a848120ad98011535434d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch492 : ClosedState 0 238 (0x400000180040004000010000000000000000000000, 0x10011410010491118410000000000000000000000000) :=
(br 162
(br 128
(k 6 10 0x170a80265cbc01474102d9405639b5b2aa3678a1c9a30a481fb4118a3c5300585b405a085a4a55d93d)
(br 163
(k 7 10 0x1ff83f695264990fdabc1f2035dc49691bc1e5c03cb87a1595d901a322d2540f9034090197876312bda01e78af1ffa64991687ecc116e783e4010241d12105a4126527dd20e072e01cef2e1ecaec93ec170eeca0704818ee55048d982173d104aad9156d)
(br 149
(k 7 11 0xb2985a014102ca6920890a9a13ec2fd16c1f224b98a6221aa3d34946d7dc704c022290445209945fb2a0fad8dafb5e11a1b1e409bc6105de8945a77c30c20b16de8ee2dcf692341653308b427deca682d0081fb73254905)
(k 8 15 0x24176901c122a8a8091516b48e8b2554902faf890ee1a55338090d2f058108220c486e540480c369a22895a482f62d11607890da481b4acc8955e8ed78b255051506904d79ac0c051b00ef69501d26246c8e9b38eaf15414543f608a0a2a1241626042c63bd84560b1c940c4c878935f12578d8f6490d8f64969056506c1b35877358185436fb8e2505c820b9046c2d9f594831205c5fa4115af13))))
(br 122
(br 92
(k 5 9 0x16866160f4a31a2d0f42ce537fce8ab4d531944a598f)
(k 8 11 0x448f41d0687a15174d05f0c2da89ada49d1133ae9e712d4c65614907c2e1d03fa951ddac2c93074172a0eb58166505a51b02c14c48b80e0902da4740ea892d12820343a9a0162459154924cd6d3163ba1ca614a4f6405e91b04a2951074650585ca40ce1008520b411b09625b4cc3fcf8de81e90f496608dff133a05206d614a2cf496024b2f69f008da98358153f640bc105f2290cd04bc148181d2097c4b6c38e53fa0b09881e92964ca920825225499984ab66b17127166d0d0246709a780a6b8d1d8f))
(br 98
(k 8 14 0x2a83964e92d01c15038b806ca038550405504bccab2268b41443c0681692f8b01cb236019662a30a68b205ca40c4d208a97b69997ea736c032cb0d0812036d985fca70cec3425a620687ab236d54c34200d3d3e617f104b28b0d8155915e29092641fc948945c0db4bc554682ec29b1e1676cc201b6c152cb0a6851591b454690682a82065e6a36d56aa01027b6114f427571a2d36cb347f891e3fd2f73)
(br 82
(br 134
(k 5 10 0x12c7a02a66f28878a2b20087a8a288b819026d02d5605954be748fb15)
(br 92
(k 6 9 0x263d71ce8cb663238dec05a161aa87a0d38d540365c13048960bd84c8f28432dbb3150b)
(br 155
(k 5 8 0x2894c8929cb804c7ac22a4fb0564f643b944aa0e591331277156d)
(k 8 13 0xf954870d2deb83a0d2a8b77c0d07d806891e8545c0538f04a602d9984652c87a2fce920e8342a8aa240ac14904ab66b028b8d6c10d929551515eb65797e45bc7896d8f104152880f1232808b80e151d0f6ce130e5120b80b285b260b926050d00e159d498e97c58c105ca40c14a8804541d896d331440a8297e4590ade8590aded980aaf8917a2a8900615bdb327d9123b626bc6f39204078fd2028d6bbc7d9144072e00c2a2e038165b151d0059d8f55990f41544c787ac22249315edb36d19))))
(br 90
(k 8 13 0xaa540a624a8146c05034a4d40d06d6435032643635157f124590686b156d8f01c05591b0543d7f2242b2a01855ac5905311641a034a7c4cc050a9af580d2900594af0921665391b2162a2927c81a01808522a0d8a42654af149a82a59204ee510d05cf112af028e5640e0cc5c0c35988da360a9aa08330b9ac0c19858a41c742907205698b0d601854cca5b401949a8697834c5998fe330a5ac0a621b2d)
(br 74
(k 8 13 0x1cc86cc135145021481af4031982e5519990d8d6842240bb6c10b4f8159f609a836031e93e14aa8ab05b403965174a059885907d91ccc9f3642d831e0d80c013d24c522ac16df10ab660f404aa4785ec91a4785ed8060dc10d7b29701f6471eb68d58687ac1e87a06512bc0b028fb0940a3694ec87205b3017b601e09326db3ed0af028a8583603650b215af06a1a0b02029edee78038e89d075b4c46bafea0b81c061d1b4363c81018557ad20e8816d1a869481985e64c4971b03b12019328115eb6d004061535412f)
(k 7 11 0xd834b2048180ac11506a9342062065781567a46a2cc7f586a17c836356902a621b1aa08175905c0e3cbc0cb191615b34781a15019ae792e0df48673a19f398cb4db60a7c0d2c86a2a1a818fec03348012c998646a93424e87a1481a07a73c692081b6906d054c2934806826a0e8896d0d8f2fc7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch506 : ClosedState 0 238 (0x400000100040084000010000000000000000000000, 0x10011410090491118410000000000000000000000000) :=
(br 174
(br 162
(k 7 11 0x579181454a69240c251b01a7d0b8053412806ed24f40240ff6d0308c12364989f937e43e87fc9217eb02e5fd207cb69e9480baf1492e4ba3ec97575fd8b64101fbe903e4f49413e405129ec3f7d24ba3ec07c853d2da0ff01fec7028de16079bd9405812bd8e1282cb20a7a2fd69)
(br 122
(k 6 9 0x12c570d846960088da614590b86ce60b908172923511d20583fc5747052665ed24b41015361b0a48c0b8361c9f16ee8299f7f2113e5262733d)
(k 8 13 0x82c5b0855e825e96059a4f4358cd344b1ebe96802979cd02a200af67f91b104b696b21cd4412534d4e67a2c8946602c82026a3eb9a589a008cab21684be8d87802abd1f7d2970145fab304117e97e38351b7ad82fe149243fba11a419b69497c38d207a5a73042f65eda52fa1e8a937c9bc7afe1e86852f69a060be4924115e9b2a704d5a4611a4bc69c10f4cbd70e02c6985048f70439b28241a529cc2c2f429a4fb6c0bfe9cfe19884e7e25e558f66720978fe2097b08ff404978313d61a17d57)))
(br 167
(br 134
(k 6 11 0x160359a740b0921782ae4c9b71cc150806b3cf1795c290e834490beb8705366034bc0da12fcb1d340d209290982e5c0f9571a47ada56264a2032f46956023682f957617d)
(k 8 17 0xb63d4d089f4362d82482574a04d043da68ac24cc28a147a0923ed348504958c8123d8587a0904a5109a7e412028188216998b15d288d4102b3e208083a1594bd84998148480f93d2b19871fcb614be916ae048f4171242ef67f134fe2f2bc380abb2b889f62c459447ad2574a098268216a1c3d8ea682a297d093303a174d1961144055f424cc288a23d094d1916d0ae73a0e44a054d1a61c3d17be89305c833214b6a68b2178724c6920cc8030494b6be9980a02a6a64647d73b3))
(br 97
(br 74
(k 7 11 0xca4669098b31eeb882029ed28a259358d0f4937a9ea2f90cd34822a1eb4856691a9484982192cd0aca1306ab3014f864a4af02882b3292f01419293d0314a35084461969df0654a02b4cf8d235490b)
(k 8 13 0xfe7d07b1a035b02e14331a4ad047d0a469972b0921411410538e4d3e84ce8092d8de2f33214123202e04a21e8190812469a1188842237d05fa01ad87a1234a090a2b8481fd03e4f7a4af9c468bf5c924134872051b4cc290291864e69a1682e348a4ccbdf6cc6dd4a35820b00cd271b74f4642cc6824160285f5e0602e04078f4e4d8328d05ed99a3db379d425e9a0a2011fe91a03a72f7d35))
(br 83
(k 7 11 0xb32d00a2228beb086b15090ac09152d856d630acd5c845908c54238512c2315410596957046fa2a12667309a30beab82e30be8a9a8690dac8d23d2d87a0a221ccf4092f4d47ad2562cda44613046c27a0ada45212ae1440a99a51f53f1a20a75665a2961c57028886a237d6127c2318be848afa851110470a04ef4d414be84ab8d61b08c010929012ca29692b97)
(k 8 12 0x118248115b480c8500c14262a1a544511b0ad5c810740a46090a40aa22a4099435049481e7869510b62a038500cae120195ecc151f55c2903356f0222b690ae24411a8d966230284c12ae0b86d5e050310412b31f4d454bc17008017d1342c54bd19cac617d5702c44290f8522e528c5f40ca500484625a7a1aa9c0f4b6740fbfb08882d9d1a87a2f0bd5d85f41eb094b3f0e538ae037d00cb30e2088c61691197dd)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch515 : ClosedState 0 238 (0x400000100040004000010000000000000000000000, 0x10011410090491198410000000000000000000000000) :=
(br 121
(br 90
(br 122
(k 6 8 0x14c4852060e8a83e3601b1e33150743e370a0d64229032581f952551e539b1b410a4859b0c4420d053d)
(k 8 12 0x12c3d0123e364b1121b091e82ac8962382829090d052125312cd4043c1b1e90a3dc70f50ade0d8f45c3d59809663d89070d6721e9aca406d1c247b124b87afa1351dac0959998b889870cc14b6b5d9808614d09f617ec78530a0bf4f4c64caf59e6793766cc140c67258ce086cc040c010532a6bb3318661237a6cd4741b208529b35131fc663791caa01950a5366b0a08ef43545c08bd239d33c1fcced9816239b33c614dd90515))
(br 104
(k 7 9 0x5a938f04b161304ab38f06a41524b0bf83a851283a25bb0744b523250982ae6daacfecfc7a700a8f608b2c3426098403197f0aa89db60846256136c326160deab8c125029b637fa859fe1281cb20dbb2b87)
(br 97
(k 7 11 0x3014292492d4cee028040cf4150544cd711d34478f050669a1cc78180a130cc74331c80948480505202070e0180105a50ba6d9804948544c2b23454141500a59a80902ab92c093b9e8162a0a8158e010385)
(br 83
(br 98
(k 6 9 0x15018ae308a82f15a9351521e2b96402a62cbb8ae156101402067a0d8721b0f052025603c0f29130d8872f3082ab85447bbe5c6310309)
(k 8 13 0x58f5939b94c14f98482fe42905ce014f50a418f00482a7e211e0a1a8246d640b8154d1eb3032cc6a2a08ecc6aae00d4c0dac854d71e9c35304c23040b7ae12097ab93e0605c94060d47b2b170559014a557108cc57509a94a7f05f9ca5d7509580c3803e106c3e5e8d0f413821ac1ff2485e3cb3731aaa94a1e908cc0ed59a80a680a1b00c362e2a63c15331d06c7c1d149521f4f9855c234b0433e2b0a06221572d8e3189182cf85cf41f06c06011d4111))
(br 69
(br 167
(k 6 10 0x1d350148b094f45c257d0eb081b851a8583313014040d85c29120ab78e8484582ab8928515494f437a4a143a1e904946d4c0f494520517004cefa4394c67611d03)
(k 7 12 0x290ac2894598a828ee36208241d855981806050ac0503250240602014061201d98e9780305014241d02d98366a398233e0d854063b0ade0d84c158555001570a828ab0a0b9f40cf425056020043fc80524ac142b853d01d27caf41d411104c1c6c0d9be143e8466c4c17608567d6f2504449871542e9a30be82ab82e011283d17ee38176d0e602d6527889a49a9050353))
(k 8 13 0x1e8080ab227d2c7a339046c441249f2e13e822823612a1417e829e9580113248024204c3623360852c261bc1004dec1252940124b489431059659c155c7d4f982610240b523a269040402d4a48186a1a8af1f7a5486455ab23f6ce72a63f0413248558534616090204b040aa645c480fac890d8c10e9186d5c2a03bd8707c3a0283a063d950f50a4137e809553d4521605a08986a8520805a93d492b12441428585227f8f952066831216011d1110401090042615617d0f))))))
(br 109
(br 157
(br 167
(k 6 9 0x42819848e976241d058ba4a9f51c7d1d931b2ba198e949187d935131cb64cab93afa3513)
(k 8 16 0x773921436039910a6c4ac29742c852ec083a2883a14ba00919490a7a2b8995e0066502526a0040c515d0a47a1985c291e17998d44c0091d2d0a478d44d9f61a2e86c1d2307402420a404d402ccd74021989868461e8d92c149a88c3d21031269d7d275ac6aba8e3f90188846a521214918e88e59118185a0b00c120b1d26c52a2ba01806ce00954a401e79542c7b0a06d5c4d179a89fa85ac715e1c00bf8fe5a4292d5d3c30bf9b661872b63))
(br 151
(k 8 17 0x9e5a09868260e0385efa06a6e3866079291c4200e0f01f58d5fc9b01e786b1ecdab81a5f0e4d29407310bc84130840cd53c0f2b81e5787268460715c4d3eec08466a6352f1ce5e9e0691d371c0430c38260b4f00d0b87f10d6972c81d3c019086916a74a879780e47069161e9b122785e476108e0228a74529e3a1853a9e4e8424b91b0a38461e1ae6c9b8126cf4523fcea996829230d11)
(k 7 11 0xf67052068e05a661e3a2e80c363e07944365d03e1ac8d1ca40c5c812b80c1e17c381a474d19c7a1080662529e14c065e4f0a61e034dc70f4354b94958086b2551c1a3f900c2b2928cb8475102c0c5785a4c6c1e8e97f672d0cc2c949d0fe4761558331d2f6d2953056511d2045623290f11)))
(br 145
(br 97
(k 7 12 0x6f01058012905a027aa23d98d660aa882c0c84238280d6415948568e3788ea23e1bc3d260b0cc2e47291d2bc1623948184803408ac2c03b331803027c87f2667d2381390de9b1d26c040f33151584ae8470505612638540c0927c45dca43b948a677053d85)
(k 7 14 0x398544170ad98ae08d443c16e643c542459aa894156f095442b038a263157715c1e078a84804a8888ee09378a64aae070243c77379444c87848aceb38014f15815b30ac2a1151128230a0675e0615091fc809030888e632b9708504b68182e0e00412da56a62a856170a88c243ca407acc2b635d18c940f0ac52062e83c54242c048780f09288a815091193))
(k 6 10 0xbe1c617d0898e304361cfa03a78463c0f02d3c214704c35345b498aa428a81c2d2414ebc8528bb9081e460729))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch531 : ClosedState 0 238 (0x400001000040004000010000000000000000000000, 0x10011410110491118410000000000000000000000000) :=
(br 92
(br 98
(k 6 12 0x690b42573c68cd8d3df19527b112ba0512926357c0ec6b383fd3f97ba80ddf5f8bf5601168fe5e8a2a8aa01e301a498d5f0059ccd00915867f1a5863fd2f27)
(k 8 13 0x1140690f84026899a5a760683b28ca2f338f60fb3f081d6f229dba8b22a8925a1680b28050096b38051fda54f65e4e054470500b282a8911c15d48d0e6ac052f450058d1786852009c80f8d05552706985258940618f0c524905650943b4975069390a4d435142a8370c0d29073a21cce88bd2d202a4938caf8ba1740aaa1f7510a1a1f072bf550f82b28322fc687c1f0b0ec5203c0fdb53902aa9381611a66ab2378c0fd5f2d8179a1a8a0053b65190a4caaa228ea27258280a6b1ac0a4e2a890b1d4d))
(br 84
(br 90
(k 8 14 0x4d3508a9a721e8e46a06368ea7a3905d44270e90455120e0ba52da1444652725a03d040305dd64a0b8843dd42928cf4290c40f21753ac8cbd155c1dbd875398104e4539231140a1888685441925eea651702992ab0908405cbca4d5140c0b815d43136938a2ca0e07b46fe03d082e1d2f08a2e5f8ea68a812410420a0a92ba84205cbc16290522e493d3501fa12f2345571fd87a39046729a508eafe36a68181888542e2ea19816624e50b28383d084e5ec31054960321810eae2390286221a1512dd9)
(br 98
(k 7 12 0x48ff4bc9604a24894b0948e2a820f874053fa98578b055b46a0f875ec670fbf8783e1d3b0071e2b918d51dd40ef7d5607cab876bf2d0d43511bd8ed343d8ff4bc4a8b40f1545852da661d9882a032b9087a29237f4507215d11fcc4cf23cbdb4931c918077f168465e0f927)
(br 74
(k 8 11 0x8d5ced03a2adaa634a7c2e2bba912691d0f15d8c49f59fd9e2f270723d231a9ce0beb978d21eac86a2afe048040ec955c06ca01854350ec8d5d147127d10aeca2c80c3b57451958c07019442501ba82a0308d5d1439271706a2a349c41c69039940f09571da11fd803b88151eb6806e3d6ea31b280b14b6a4c23bd1640ee24e0152629453d40749757f0740f139981e27234dd9)
(k 7 11 0x15cda0e9183a6a0f5b7641eb68d4ae1140a3e00dd43d2ba28bbfa98120b998646a0247c8b095b4462eea1982e148fbfa08ea66afda4cf378bc5f23a1e0743fe510081e070295c57c9190ea2e152282a45eb6d05c820fb280a5745014ae3a4639d7e3a6a7602b279e119c8021c8b874171907f930f254b672463fb01c170e8a82bb25d85415d9eb6d27))))
(br 180
(br 52
(br 170
(k 7 10 0x10c9c8a175d405270524e4c82da2ea1e1a1480aca01434c66887ba80a291c93ac8e300a78de290d1bd0c0f8778c0f5d7513312379c938380d21b29140b929ead139149380a10b7ba8187513da8437e13c787f3110a785249a72d)
(br 114
(k 6 9 0x27268964a83c547f609c1c1e150543ab7878680e590088a379386e881d234d390c60eba89c1c13aa827496301c0a6b1d1512c0508ce49c49750dcf)
(br 82
(k 7 10 0x9c942704f160a91b2828058a8281c0b6b1eba85a008b4cc1d13918162d8f09c1a1f199308a05938ca274f2339029128381a4393650866b251aca5263927006059545433ebe31142e89e1756d)
(k 7 12 0x729201c75598d1760f150b01e5211a48080d8d04e463301f101e1a320542cca3a9ee785d294980d070522a51936505515931aca49c0ac687a1600d7465d5b408c3c079088ce47f6018161b9f7b0e2280a4e12415945101454d607f24927aea095945d328ba4e22b594b686513a489f6329d42313e49c7f6139d43111b297e40582434077a188625f92d394f))))
(br 68
(k 7 14 0x4e7d0053c0a48c124e2f8829e1e90df42f938294f3e84808a800b1bd69e436514a9e7b751c431cf27070393adb5953c450284e022784e03a2e207e202d3c757d1040e3a9140dc5fc1182c39092719489270708a1d0f218164e54882270b8f004cc1d0b8caaa358142c8c54391d5b40d344122c9c4513a6865f14f1d5f43abe88a2771d12d)
(k 7 10 0x152643df403038ea278b1644b012371054063eba9263d4524c524eda2780375035144f2f93dae7814b680375714f08a46337d7f0476a03a1f091144fbeb5233903e1d139188d0d199300e03651142a897501fa498a7acb55f276d4d)))
(br 102
(k 5 8 0x114237b0f2386d15288ca72860794496175b4a42319a3d4ef1394f09d02297d)
(k 8 13 0x120490c42d225a087d2319938861069416d21a9e8721a9484a28891d0ee6f390154436a1c4ba912631450d946f368df160cc06645dc69dd45124e0e077c44fa13f816872857c853a89c8a414f04e43f13fbed18822f9f7440bc397c450d5953e847d7f1044e13b4b2432c68247f39e02014870e0741c72434f105f4bc2491d542e21b29040b451121e0d554028e1aa78aa863a9a2a678627210cbe1c1f10c4f4209c743e5ebe0a41f3df10c443211ad087a1a94bf84331072d2293317486425e9e4782e66354d03)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch545 : ClosedState 0 238 (0x400100000040004000010000000000000000000000, 0x10011411110491118410000000000000000000000000) :=
(br 92
(k 8 14 0x114f46522c2875229e83b6522c2ce87a858f1941d8f02604cf435a400816147a038158c0ce1804d594609a855053d752148d54804d517dcac7508d941821e460702b28468b0a2143e07652291eea7a328cadeb5074548a6a9a3281083d4d1ecb0a0765a77ab00aca12bac788aa67a2d48bb6005948b5632914bcd5f4134283e3d0c30f252582ac3850f9183e01070f647c111d541a1f13049a505afe4473187fcb231e183b191f056501aab07c1a5fae4d1340feb979183d0d13455f)
(br 108
(br 133
(k 7 11 0xa119d0148a030b00d946143b88f60d1d8052b9d0d2222b06c420e99a6a981f110ed3584034cc4c8a08823c934878e826671f87090f60d21025f72b9d042224d02569f72695a984911085358425018ac3231873d03e0d3d03e4569094f69c1d12914290387351243b01895c4031286c32a4918c4250280ccc44018f8063a258763)
(br 115
(k 7 10 0x587c5f03d461f1e95d28122690898698513a9a1261016123d871345e34d194a0fb486af918523d1c6069ec7cbc218083a1f24d187a1bcabe21852690d052493d0f4de010683e5ed37b4e5187c21dd85806691a47a027b02f999230d8735)
(k 7 12 0x52351348c351317c26538acbe6a0bc5a56111c6cd194d0917c6a1180c0a4216242be260b96d9a472540cafb780c7c2435a41d0c392318d82878bfc288e12048d23887c2ce83a26a388e0d4961af80d47008948b42824761c1d1280288bfa9d258c010e847e571a48970f23dd803d2445fc9b52c24629984330cc38bd1b090aa491b11884230d5f1365)))
(br 84
(br 133
(br 188
(k 7 10 0x2508d162693c037d35450942603118b8560d92c8c690db240c261222cac140312817471a49a3e120188c331192b180f4ca28940625a4c164682220b8744d1f10829098ffc0b954ea084a4ea792a9d876389)
(br 204
(k 7 11 0x18c9e471f41e9da68269fa209a4fd1411349e6a099ba063b3d451924b0bc6c7c692580c74870ed343d11a7a287b4d439ba473dbe93c4c242c878c70e1ebe8a6234f0507c04e8cec04e8cefddf44728cecc70e1784a1f1044e8d3c1d22c7a761ea7a6c488a2509e3e0b87d1c2445128ac25311ca8e427a168ce3e0b4128449871243325e56311)
(br 196
(k 7 10 0xd4470f8d435109e8123545821893deb4f0470e01fe471e81892472311630471d0f5143d138104e88a0826f420a69f7448c136f4240a0242e9fa24a88127fc58f4440c4087fe09ce84903160484c45813d2b0f)
(k 7 11 0x1189fe22c608822c73a11d3d0e00c4a2e450ce8e019788a0a98031d13c1e8a0793c4c036704c3a0fb0062b03e05ec465e1081b2587f42a4603fd50207cea54ad1c240d80c5c1d09074544d03df49e8a00df744d4450844c11046f4113d5f7440c17098948a760fa8a6a22894c413215300a1f0fe88a053d417eb243f9814a89895c903672b3d))))
(br 115
(k 8 13 0xde1e3b0721e0ecb836774a17c56018acde238be25f43cbb002fa2d0f0f9d83e9e6615a2c7a0a208f45b0b82aa30928d04cc7f0f4447f7d1fc1d0bbda68f69e422634823d7885a7d4050bfd32a6215a4ec4b0bc5fe2f84e64e29e348be3d75a783e469012d3ea17e654c0da0a147a7642824a6298aa78fec133281f51b4afcb9188ee50a411d18e85e1c0bbda68e90794dedba47688d23d1785fba1ea38b22f91febe8216900c6f3d294f35)
(br 121
(br 188
(k 7 11 0x1d0f006143646448c6de0e0df46fa518057c2310888982231afa2c14051f624692580c69050988d4846351f422a601e46691d1f422262f82bd82523038560ac6028be7d2347bb1b41f1b10af66307042fa284857c22264ff)
(k 8 13 0x2502a98520887a11530743c15ec232bc522605470a44a0882b18010e918220a133b0ec7d05134fb1204cec24bf8288d48c93b0c6de89071bc2208bf8228e264ff0fa2634918d411ebc8cbb350955e0d5fc8e522604a2c7fa922eec143c70828a5e55f08825072ec161d8c1f209a4c5204576de019e8287d268286a1302bfa9856149a8fa7b131181215af82878560d8844c14be9a8fa1f2306c5da983cac151c0509419055f01e1c0511630d41d230444c5f08934146d0244c9fe0290a2352763fb))
(k 7 14 0x1ec02be66804950a51884170a804d44c9503c2e5205ce4c61f02c3c0c1f10266231587978c60f82cb6170f6f2384821010280e131511cc6348784a583a0ec0c339d8d8f8368e0363e4b8161e92471111c2403170080945f2de2ee751c3c0083c943a851fd8a89903ce4452e96460090a2a27a58380f278b81e1203c76972b012587a1bd321e0f9151341))))
(br 76
(br 133
(k 7 12 0x231587b48a42482278133f0e632342a27a28564f09350ac1f49ed21208a0a98a54127c261cc61f5147d27849acb843a089e2f350625a7a8a00caa873d318287a638901f0d191691269a70d42df77d0748a134f13d3f0e1204c243100c84f435dca5fce8741092252d6311e9)
(br 115
(k 7 10 0x3d0f44c12024822b0f48242262791ce84f3d02882260f4ac224f8bdf49e279f65da54c0904c04134f04c131e91cfc39d26d8bc3a1fa743956db468bdf43b9bc06521307cbc1f3d4f35)
(k 8 13 0x63006026a0185223a580c042612e54de031f0900c3d090844c090a9ac28c63521cc6278465c670981e53d2124298c01353a43121b4886770d4c4a4252c74298388c531308c5313bb18d0e530e3d2530712ea74393c04d4430026a879709442a626de21cfa14a78392646158a6fa10a7a1c4c2438f48bc440f0030e63070986f4f5ea6cd45401c38d49b6303a1286318566a1e0794c13d15a8060104ed5bc1301c483b71178881b670981919879484f486a870253c8904be809293dd0e265611976941)))
(br 134
(k 6 10 0x117602091d05f1f090b804010042475a46f0481d3184d48ee2f9f54eed94170063e1d097505c2c8789e2cbdd1be8024f1f45)
(k 8 13 0x214098787c22823284c721f0d2ca1311091f4cd05a121e1f005653a8ea691d22848d24585f72b9d0ac220469aca4501a1d11154ac450e87df49ed212011690791b2c281311be8477a09a4cac23114153056d227ba823112a42256cac60d8031ff8374a0f12918de0e0da2cbb2b29828252345114821d1144a0308a1d09338b0242a8344c0b4a5607c246c1f208344c8fa28049799913463a4600dbc77050343e1d0919695f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch562 : ClosedState 0 238 (0x400000000040004000010000000000000000000000, 0x10011511110491118410000000000000000000000000) :=
(br 128
(br 180
(k 8 12 0x31984097a98c1a31904121eea6503e0689ba914f4268b50c1a634b00f326d01d06807459e0e85d34540b3088918092a81c03a203a693e1d0f42c44632d1b270222b8d04e6447091fc9a0103c1c26c20381a5621a689a26b0a0a580f091e822c60698c1c3d034241123b082495c38458c15940f4ad1c1e2faac348b1e82a28120b2345909470920e862f83d5fab0d01622c618c4920bf88856074d617589)
(br 188
(k 8 11 0x1c3f8bd4c3c3a915641422905a44d0825ea6d1070fe2f26b45a5646c0280a1eca75104aa4e7617a766f0f4b2ec273b01405752285501271b0833e7d43804a08083a9b560e9f41d4d614b2b056b615a75043e8343a560343e1d2b9d0903a1586ba9a57c2b630755fd11784f8bda4c44123111ee874122806ebafba95ee8d22303b0e7d1f5fc5e0e8f6829a0e01d0405450a20eca752b08a1184b23a9417f116189)
(k 8 12 0x3a4e139d8172707d672b453d142c74d3eb483b959380a75139d9ae0e9161c9a360775d0e2849c271d4d3e8ae882610b4822bd2308c8e229db6841231ee885a1d0b823d1045b4cd2a0462a9a4788ad939c817d0e2ba24dbf1f415139fc038f876861c9ac217c2d63d11a26b97afa1c23ba118eac60747141230f00f0e1ec020020fd14123e5112761391a3ba0feca044fafe821ec3120f9)))
(k 8 11 0x67807c8bf2ed25603786056500aea0cb4afb983e0d822734b070851127b282296461cdd4126fc445a7365051cda4e400bbf7511d9046223495cb81285ba845ce240aa2806a682831c7a48bb1ffa691b28be02534990daf8ab48055f17c7a2a31843a2859e95806af98c0b3d7517cc63d6511891a45d0e9d41eafa1d14540d01a7a8a0e88e8a0122e85c3de8162fd0d692b35c1))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch566 : ClosedState 0 238 (0x400001000000040004000010000000000000000000000, 0x10410410010491118410000000000000000000000000) :=
(br 139
(br 92
(br 82
(k 7 11 0xf78238c34645b550f65b1d2599c2c070d9ac030ac58f609d10563215a3efa79c2adb6f65b550583d2b1ec1c0ebd96c5704038147a560e954546674075ef04511296634014ac2a077b2daa82fb6d85a980b1f02a92aa038f4d6050d5f)
(br 114
(k 6 10 0xb2ad5a0540e1a338679ab428868cb49e6190694814dfb7404dd8d0d63d0315a28342bae50aad5a55eb87b43f303415551949)
(br 98
(k 7 10 0x5a42f90051bae491242f91a5ea4947df380961bd9beab8d02fbbf6f8f75602349244910c3653a3ce468850169034a42f924f9f687b16aac5f862a90a02d2009cef7552c948028d499d3d41b34e74a4550cc05a455fb802ff864688659014953)
(k 8 13 0x168641d7b1ac0a3d0b07492aa0b48a3d86e181a552900aee1b495fe8ab7e05964aa2f9033a26082c0d0342da40aa042ca46512a4f9825f323ed4c1695416d20aa48aa05c08aa2a533a2a855290b6305f269148f327da980b6914ce869618cb197fc0e914ca5a0684a9d49190863a45328086f6914858022998c299d81004922aabee6e13ecda689b794320a7b48fbe7034b20ab448b47d9b41be891f6afb007a5a42f9194865949f30a4d249633f))))
(br 162
(k 8 13 0x39c6d9d0ab26a60364d7ca300509098c954161a591ac36392d630722fb6bb802530aa02be360046c650f5460141611ddb205824aa36be6c86d4e4c5303a9a7d61d30ee1a2c80a1a522accc020c9fa083fb955403ee5f19a4b1aff42f8d33a723d17c6c612fb688220f388220859557c451471a82c205414d63d1041236a7262983a1705c330c8ea681fe99beb0e980219a485a01416317c849a6f383a55f7082559353001170efb82e198ea68d7971fc9f6fac206c757c2a8fe03ee5f63bf)
(br 78
(k 7 13 0x1b9c664371ec586e24e084124d393c4f1269c9fb9e0364fb368fec5fd1a10c74e4f7f179ce3fb68da9d00533ce0eb0e9a6838524106ed36f0cf63076994cca2c27f6a74c2632fb688b075b4450ece83ac3a69a2a01761d34d22f4414cc883a27f6309e4ded017d34d612f8827f636d03)
(br 85
(k 7 14 0xc25f184bf321b23ec2a8380c290d9336815012c834f353e08060d29f068744f502c3ad2279aca418e9c050427a34ab461489ea74101150a48200416d24101ca6646f149adb40c63591dd326d3ccbe6324e64da521b9e0fbe6020b27806148a96585fc0665b690be482a74e11cb6bfa7f313d84bcf31fa9ce52054e7df31041ef9be93d4c4161931940141632d)
(br 155
(k 6 11 0x12a9458c43329044305904ce04017494cc65f15402fa4d005d25315402c629984c69e20af8018b074c25f7729a6d283a1709a0282660e33cfe2d6359)
(k 8 13 0x380c1a2f00fea06b480e93a216c1c2a1ec09685b07c3a4f90716c540f85c9f29507c1a176b05c1d07973056c0c071b84bed09f61fb3d814d0d277930e486c60590471430dc3604348ec5c004b49a727143031040140e9ac8172c9074c54059489a291d06802d34107054060701c73a234c1cd25e538d6392ec985269632d01d6a1741e5c612fc984a0bac84fb03408574d362c090247fe429ac2c63171344a07fa182090d3584c62a1f74d649d03a9ac25f076d33))))))
(br 151
(br 109
(k 7 10 0x4f07064621b3f0049e189f968ba008381f93f2b19e2f071f52e56169a51c168041d0c108af84108af697c3418a9cb43f2b639306231d38629f9e01a2ccbce94e9c10cebe82a9b4f2f0343623834840d334dd3)
(k 8 12 0x5b2f90864564290aa65f1cc56c7c22d856c65f3119e622141c640583908bee62d98d9e2da165cae7407218a67a218734d535b06c2995828487315ce9a6a70a0f8025ac20281d7c073f80a4f2d3982603b495b1b28e62d1cc5f04868b604052174c54d3030bf26568a0380ec2698060e03a8ad87e14f041c15d3850ac1081826567214cac1415fa873f521948161521a6838480a075f042064d8a41c0701bf80ee62541c3f038020a524906c0a01692b631d))
(br 157
(br 109
(k 6 9 0x91b5450c1ad22e84cf4a6388845d31004643f0641f3c5d1086e66312d0f40e798ba327e56c61985b3119e78fa4f2f0ec423099a69023b0fe45b632bd3)
(k 8 13 0xdc861b90d6c216110c731cdb65424250495614be0c884a308432039e01e64da217f01d3a56024dc093f73630c4422b39a98260b57451099f8fe004ccb69c56c609ad81d0057654241d5f0042b1906457a673850d0269a4904c63052b0dac25b03b2a12850b456c66600ac60e318030ba6422141c261e89e3785d301d07cf3f80e56c6322174c1e98c946f850714cbe6305736504c371e9f85b134fa13da348147ac25f29c9895369b90a5f09a126eba05730267a2d9f4241349f66ded0ed321fcce87d3b6195d345))
(br 145
(br 162
(k 7 11 0x1a12069f5cf0a4b90a76c200973393686872760f60a12069f614832f3a1d80a070d5f042869041e5c0309976af1486c8a1272d353013c20284e7400ee8c50405098ab0aca2a60556253040a39848c8fe023a42904050380474fc008e80a070d5f63)
(br 147
(k 6 10 0x8504944411cc250bd207424822080212857d27f6812d310d34514f6109f606c264d4c4d0741b2606b9af8e60a227e80e79fc5b4e34c6d09cf2143afe2d4f63)
(k 8 13 0x5d1150a5d4c999a631ae8c80a852e8ba85e1024ba3ae601424b11491e14c45110a7ee6429758c31398ca25930cce6bb025a298921f6114d6c1f3d2f8ce1f6300fd5109aa41ccc55e52030a0f60242318c88519214be422ea15ce7400c28c6ba621a2ea14263780f908677462521b014110cc228ad9050a67af80cbf9ccfc14944073d8c741c250c60a6217c5f533182b98c65f0a63e1236214cc85310241980988da08b123828e631850d0cc09734559)))
(k 8 13 0x5812c853d30295841d317c140c0a630ca8498caf4c1dc2824fc39ac853092f92ac6560a1050ba63182818189b80d2780e98fae70a018dd04035f0dcfe1896b3c052b39b1838248de9a04149444914809be145b3189ba637c48983d3dfa94cc64a1e8d83863d3214f4ac6d7693c39f69b7d427f6984bf2e1cfb4bb975316ce66e0b41fa2b6305a2b63130dc4f610349f260dc9fda064669ac2da63d3038b65)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch583 : ClosedState 0 238 (0x400000000180040004000010000000000000000000000, 0x10411410010491118410000000000000000000000000) :=
(br 162
(br 98
(k 6 9 0x36cee008187b1a6a36e345e9f8f002fe01a5e4c07ec0c812043f67640b48bf54c0f56c2e31452fd94b20be3c62334161)
(br 82
(k 8 14 0x125023d09d58165f4a05c98d60d9ac1f6470250fc8b77a6b0b3d2a9827bd5813408f42f6cdb2f17e80bdb0f427567597b68aa13018261219c685b35ec865822f0be98f07a01d923f04251cdef6c551579c3d7307aab1f564797a985502aaa0f54c051a2fdab07b17e9b42f6c6d858162fd2f3521482328dfa13248f80be5145433008982f90cefd245c0a9242c412906c2b260482ed65b131d61)
(br 122
(k 6 10 0x4989f030f6343fe08644284dfe7d9ff1e0f4766917e8d28f9f01d05b4904922fd0a4d28f24cfbfa9817c8fa7c20d2a4817c8f8660117e51242f91961)
(k 8 13 0x558162484e37a5b2933046ae927d8aaa31551a0b0d0caaa0b7317e816091ab68c2034dfa1509e183a098264fb0d8f1cc0b46869481655aa815a39f02b465961410ab4a36c2d3e19a3154321a36ac91a5573495fe80fd558b273e5104a50ca4bf8556709a4c190b0653f5b1e4fa342cc49a5bc52cf8644106c6892167a3f91e32ab555fc89f8f23f5c5939f28039f22585fd5f2cff14a0e4f95450eda7c2c09a0b0d187a0b5902dcc5f205955560e85d84599fbf))))
(br 158
(k 7 14 0x156970b3333a2c9f54fd200802e9310d94e323fb00614b7f486fe94fcf274508c23fd1875cc43616674653c3483682a6349067417e883d206cec7d3836fa5e1062402038aa2cf4fb8075316e752e2cf4f382e5961184f6013300b27d8a9120e59055563e2c0a8ecee0a4540e0f999d190150b09b0a4c6d346caa83d9554c5fa448b20296d554e753400b29562f9d7d73)
(br 150
(br 82
(k 7 11 0x14b6055b46c661dc521996c5674645b4eba436749982a33ce0e85c368a82b4a3605c0c65070a9981d070745465840a9640f1600f1673771483e96c9f716106566456747736dcc1d0685cb20a83d562c5fa00ddc670e8fa37ad898a882e90f6d8f0028dab13a27d8c826658d0542f6c7b0a9d217ed3b5cbc156135)
(k 7 10 0x31198934e4a8153c1aa3e9c14c58b2369e038526223d24531613e3db57fefe0545fa1262c53d212482ee208a8a6741b0a8a432a48a4cd2a0682a7e786636bcc6d7f8f0a46680cd50407a2c5fa14ce882db1f4e22c5fa19985b4159d4f2f274f37d73))
(k 7 11 0x2273132628b398924116c1c1eda7aee14c1c1e104ca1949f27d27fb681948d90e888524103025539d731bc0e0f09f617e81c5b58de074abb2e60023a556f3b8a664550f4bd277642c9f716148020482ef4aade14bbb68a8a677078162a811b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch591 : ClosedState 0 238 (0x400000000100040004000010000000000000000000000, 0x10411410090491118410000000000000000000000000) :=
(br 145
(br 162
(k 8 12 0x1a12429e8c414c2876123a22d0414994fe1465195ec07fcd8481e0d3de902c2add0762a316ea080f1d829ea0f4527e159400b2982db0b1d0ee523d0742c34d44d0d83e123d0043f0a078fa12854581e7a8a0a65c1e8204812161a8f70aca291d6110a20a141f2e965074452088a6f128e87ec458101e8a253780f2143f752bb3581b286f65428824a37a29e8bf54c3fa08324dd68e819058684d89413525212858e8a9ab00e5c42a7ec253d17e805a9e9294120b9b65f763)
(br 168
(k 8 12 0x82854b014961948a9fb1146502766b10463134e6a6ca36b20e9641a4290441350fa8ab21a869789d0d474041b9e42836128f10a473a2148c36a6228343a6a9a04a143d05a28163a2986c4cce8aa01533d134fa6a8531b2b98784a104052c416b0d6c61043f26b531b0701a0f4502c741d630028a7a2e86c0b1e9333a1e8207974266743c74244c8073c1d2f064029a4f8515)
(k 8 12 0x264a65242875dc20949ac1e8bf5dcff2174ee290d8109713e6754cee12b583823458bf43b3b83ac2da408ecda35cc88c091154dce743c20ae89d2e848e86f09450296d7785150350a417482c83424c7d208fa53f3c018742ec5806461a120369c06cea7c291e7d2753d04bc19c5e12fae612e0f23215dc4105424ec428aa0420cc88c3ef6748504fc87c080c27a440a28420601e8a12411cc470b3aa6055141541614d39)))
(br 151
(br 109
(br 168
(k 7 11 0x1bc35903854151ae041e1f82c0f531b010fe020d034034e18d1efe9f9e0680d07ce86645530363e9c108c51e7fd1ae048f298da787729c086df4bc0b01bce068ec57b43303c8c433a13c7fd1522c781ea69a27a34020d0046b251d11)
(k 7 11 0x184040a908810180c586dfcab6d98534611100d9da72753c30a75f54e47a753dfc149de7495056753f3c03856740a9a8579d8a8ee1b3b4e103162fd056753cbc73f482b3a22c5fa07f480e159d8f03c2ac2354d8913c023eb09d24aa7e78999d0cd4c954b842d69e7d2f3649e08e74a68f2f23f6c15614d39))
(k 7 12 0x18e6c5b154dc4f631a80b9b85c300673630070b9b852914cb661184725314e6e140d354d095260dd359415088982a073f9379e008647ee6c600ca41e8b045dc192a8a80623390442b370a019f40f4d351d044061d84c162a1ca6d646f0e71a0b9b29984f415079a82a03032234d39234150b9b8545))
(br 157
(br 109
(br 168
(k 6 8 0x887a8a1ec280b815d0ee3d812d8987a1acb6473a2c9fc5e7d269a87812098f47d3581f91fcf6a783ecc82cf44d350f1fc6b2b631b)
(k 8 13 0x46d611540e0d20436610101bf93a611100b8fdb006ac3d614d13b4e4ea794e4f985f49efecf01f21dce817e9b63c17e9a88a5d09ced38369e5e3679d3a5482c9edb558136d0bf53a5f1e46aac5e6a228da261d614d89364476113f3c47278660584e3f6c4e83fd9ec29a22c5fa17604135b9d2f390aa8e4286826853b27c3d0f4261a429d8bf4da6a4a8f47d47254956d3b6122556553cc017f3f632b))
(br 115
(k 7 14 0x136760a1d83c4c7f3981e2b1b4e66f924d95e6b07a563c7d611f7b7d47d0ae54a49b0ec6f3a36d562f0c8e8363c2d9db0a6848db30a680d4d9b0ecc2564f82d3a6f0a01f1e614d00b1e1fc80bea0f0d6598fbd0e69d0f07fcd9ea612b0fa6b0311eda1082c5fa9d6f373d0bcfa1bc748e0f06a69ea562689a67934347f2179cc3d03fd37d44d0f9b35)
(k 7 10 0xdd240d81a662635fd4524e985347424184040c0a7a01a47130ea68da5606c0a3f9014ec1f82d1a0bea0f9b3500c9ba71fd3c290f52a9256c62685e111fd3c354d9b06d3b613195823471b53a5e553785)))
(br 163
(k 8 13 0x939104c233184646a4298c6a1a1e8dc72e61e214027a0e14cec853d0a70a05a0984dc448500424850f64d4c09448854a93ecda760287cf5844d26c4c80b69d801253d0d9a83d1d8687ae6c65612892c2029ac24398507f973e9ac8401314133cfe03e5d2567363030e4090cd04193d0f412350d0247ae61e208826e399c818061dc28fa399f41b2a12034fbba82128cb2a7a5602cec7a1e9367603411145)
(k 8 13 0xec6e2b08a8d050982637028f4111b1f024c2021c806570a448593b9b1c86a1d80d84af5fd48916406cf399d8b2cf398446ccf399c90a4282fd3d530f476c203c1a7a4d9d9a8763d2ac0d8cad240d1c8dc76024ee6c3b0ece46f3a02804036701476358186c247b1bad81b9b85e700c853b1e83b0f9d0b2761b9b530da1e1e90a27d9d9581e1b084326d03376106d020f02517ea6cecacd5343b42856261d9280e14e6c446c7f358d71203d84a6632b0341)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch603 : ClosedState 0 238 (0x400000000000040004000010000000000000000000000, 0x10411410110491118410000000000000000000000000) :=
(br 128
(br 158
(br 180
(k 7 10 0x236502b41131e80c07826a682462a2188263279682d470698cac4f0684c218e91a6a584d430380e9616806226219482221840c41154d2300fa20a93cb40e8aa681231b2888d820b0f2836335a9ad7c0daff455bf02a9623330abea416b08ca2ab5bf717c5fa116eac17199ac235b614d2b27)
(k 8 14 0x5f272b0881308c6c2910d240c9c230681c060194c4622d3a2118460988c752c4d0869a3ad20449a268a22904be4f05109f23fc83c8f95044400c5d14690d8e8360d9581e46829a044231b4102e132a0449a82453314428f2888362b2882a469ab606c469a863fb276106612632192c3190c1b53694109a11694508cc6ca0661bd1014f8bc5a5f278415f3188938d147e8630117da7c5e1388c060e83684272f5f01b272f4f1ae9e2f08baf3e23ba0a92c03c869ad24b1d13411134500541e46820ba2f28888a9e4ec20f9))
(br 150
(br 180
(k 6 9 0x2b1840a234d00c972b01246ca520f4a20e09a286f009346c0482c6c1c0f23411529c288247482fe03c5fa9703c1abe0683df4ac11a084fe7478483abe0550c090f614d4b)
(k 8 11 0xac0301c060248ca5940d00ca5a7440db292c650309aca4b0f12cad840acf93a08c557f445f2586a8a1ab2df8ca249a4960e135943c508bc4520bfbe93c410de861a878ea68ab083e4130075626b09a8a7269ab28c2d10d60f230a4d41d10a8e786aa72783a0d5f2f0be46149dcd4511aca2061187b0a6b480d0e8485623413194e7d07534d4231a841014f9f4af744f074827d2b1241d214d614b97))
(k 8 12 0x381ed21948a06daa209f446c96046c21a98f4454271b2883e41062c5412c5a58232908c54314b0822220968d93ec8960f436dad1270364e00dbba900a7cfc955d83d852fa401bba06521140c41329546c9c10404412dab114ca4106be882614d4b9705b133d07a2a8a034f5940f024821a0d9ac3ac69657882d65f984068052cee1f90837e2fd23c41bf105859fe7a28c2c5a1ad040401551b27d92b)))
(k 8 12 0x3fee827b27e890520a0a5ccdd12ca194440732b98e7120d8b45600f91b1518df803809881a1e81c0467740c407740b731d3f4b07e560961b2d3701d01cf03635010340f9197f0521b0121434b4fc52824a92d352f87a1b358261a1d3f2bdd03eca1d4483a04b29b83e8502c023a7ee6d20520b2f8e81e8ad21e80e0160f0a63296508b1b1d0688a650166a091d0f10aca1d076901c0e83a98111d634b3717cc618d74150386a1e1a958eb48153d0acd5140757c2b63076589c1))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch609 : ClosedState 0 238 (0x1000080040004000010000000000000000000000, 0x410410410010491118410000000000000000000000000) :=
(br 162
(br 82
(k 7 11 0x8a7a5d1cda81d56b5ad4b67f6d1746f3581c7705aeb4cb8153b8685ccc0bf38c85f8d014390284aa85aef98607d81fa7ba1f16d8588a04ce424390f8f414643b87ab40e05954e45505ae8325b3dc173)
(k 8 14 0x2d3f8647fa1bb3f44970030e1939c100afe1b9485f20173c19391ad2e6ed26087a0a92e60d232550706434155aac8b434868b43b868a40116b481a01495fe892248692e03e2168be7041e9d8e40a291ac0ad260815240b2c9545f2024e46905124d24a34949b8034edad2e068296f0c6b02a0433190bade3782cb96da43725c14a401034cb821ed54ca0a5b49f173e505e3a4907404652d0d2bfd7886802008b65e37cb71a2ff3f1052348e80839cd2daa82a0b25370b4165581502e6c6aab04550ea1407dcdd5f73d7))
(br 92
(br 82
(k 7 13 0x3daa9bf1a00a6b813041c0560878da2aa61dba40b0ec64d73c970d4a40b125f9154598d0f7e2160243c291d8a8c80e0fc1ed01e1481455541540b6c2c049bc1c05228243c05128a8c9b80702c48523b03e4f905cf01c2a82c3c3e0aa6059540e59395f)
(k 8 12 0xe5a419490a4a62c924e7dc39d711bb60dfe02fe30e3478e180ef8122c9570c4901ab0044ff16b1a01cf004e75df4ad205a4520a8aa0512c0a480a17c82ad2008540a922a8ab022a82c3c0d0595454a7dc05957d4329543c0a03854970c01016042ad205494430a82a48550142c1c55058784a0b10d5454a7942a949bc0505f9550594c084a2a82ca4542a8268c250a554547a0b0fd737))
(br 134
(k 6 13 0x3074417c7e934e1dcfcfbae0822a020702a4105c0881bb3b17ddc34b2539e2f3b467bb4a53c3be783cfc29372d19eaff116b21494c3c29152fc88b590b6045d9d814412915ed4d)
(br 78
(k 6 10 0x124fc6e052db9e3707e372933d24821e1a1bb3c54cf0db9ebe37070dc0484c0599391b4dc3cc11c824f6c5c48da6e0e0ed12376d154d)
(k 8 13 0x1ce7441c9f83a6e5a03f4c7a004be4a0e891b8372d57c3c490e839ca68d1390de04254a40fdb79b8a872370717c5f39768fc15370f073a20d30d0f0394978393f055026e5a02e1e072ce9a2451048fa175916402090739102526e9b1629dae5e074294f0861a7e7dd70bea1608681e9f3c0100684376102e520b928774c1717c370535b4cc051b80a6b1b949a605344e56467af9f46e0e2986f328b0d329cf6d150e4fa1c9f9166f053328b150a5169981372d31)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch616 : ClosedState 0 238 (0x1000000040004000010000000000000000000000, 0x410410410090491118410000000000000000000000000) :=
(br 145
(br 162
(k 8 10 0xde10434a45305128ee08434f4e12986e976f411300d6f050eca4248514c142d4537cae6d0265c742e9e97c3d2e814243704228981a7a72b9cfa23837de14be1485223899c8dc7a1d8743b204e4357447149bc531b8e85de1176041f6f0d0509731bc1a6080a6b011d07c921d128520682848e619130357794291f8256f1772e5729070f4015735898d6975d1cc011d053026f0d05c963)
(br 92
(k 7 11 0x759c075b0f4865d09026515b599a609ab814ba125f9154024288a7a2c84a9b3c009ceb934069e85f0a2b802b21392fa0f8a66f0722839850f81c357c130245523b18282631ae868c60a848e809154537)
(br 78
(k 7 13 0x3a052180a370240b621b87fc930a69a287ed31b8d34f2f9a67e3701024d345026140a130d0091d0ec6e8ba69a2a318921a3043463cfc903a861fc758c3190486526f24869f80dcf5f04a2a949bf44dc3711f20ff92435341c410264d3904f2402e497e53c379080a72be154a44a6f04864a094abc416f133757)
(br 85
(k 7 9 0x14850f8941c852f8dd5c5a0ae02960a406144a5d4104a5d1768c5d2d152b8550dc04a4ba17ca7ba3725071d01c0715c2474091f18c4715f2424146699b42f6a92c43f179480c280e155d0d)
(k 8 13 0x10c375d10c375d2d07d644504ab8925d304741c229c8dc1a1174d64370df4c541d004341c370357d5c42e98dc015d08a72372d08ba6b20ba021a1d070948a0e8941c14c28741f57a284abc58020ec75846981abb9e22ab84509ab97e53c0a42426aefa6985a155d03f685d128a8022507214411304ab9b90a2186e43812d2c8010d073f6d33002ba0053c7b1295402fa25c5f94f0e4a6fa209b89ab964c913cfa28a6f68a26e058be02ba2a14c1afa06af85529094275e8b288be416f370721)))))
(br 151
(br 109
(k 7 11 0x8ab2070780d3f3e93c574c07109a63783e487e0780876af148681cd73c131a82ab37d0c6620e58cccd36f98cd4fcb4350644c10a98d42a9481e4b92fa5f0cc3222f258c451a802453132467d4fd5c0aa274c0e699982622a242ba6421903c2a02b5e148ec3fb6d40f0ec574c148691c294f57354d06f0d070421a26632b)
(br 115
(k 7 12 0x855ce6350d69ccf34c3c1302abe499e004d55d3c0f0ae2d87c5998f557310c83babc35eaae7a8a85a40864343d0480879a9f9662b9aaf80ce984d6c459988432c25f016a9811535e2a12878ae155f2d9aa68723d03d5c0a1e87bca4d3516c0d3d132b)
(br 103
(k 8 13 0x3502e79a6051503821c68962ceeae0b4d4e61e0381e97052b0d4e603958722f908de6b4e0fd5da6351cc149b0fe52a0f92039a605039899a47379085a6a7301caf5fd4048043c5db273c1c211a968092198886093517c84097a83c054f025f7255c897318c123182fcdd8c7938209070ee1226024c41677052b291cc16551090c3f3042a632b0749009571589843512f81a4309070e62b0905026cc1090dbc430902c147693fc551d896ed522a89354d)
(k 8 12 0x352d0982d0398884e60fcbede2f879a8760f2bd708e7e1684caf941ccf454d302e784331b78395c07002de25351f8780e3182958352d004bee66981c423539e781e23beab80e6e91c1a0a57af9200ee6be4f325a604b983e01357d32576af33c7f23b0166a1e7e0784cc100839da18cc417760698f2414aca4050a67ba610c041c071c95c4c25238cd0d05808523b1f354d))))
(br 157
(br 109
(k 7 10 0x4c2fab8ec1c85134940e16ae9b86e1be8b3c5604cd49557cc84b1622eec25631ee4ab9f812078a41c3d1ac7d0f09450766e7d85086474d1f92d99926497842311aa782e84cb4452fc97d0ec6609902ba6a2e989f8815d370766613c4c4f5d351748421374dd3)
(br 115
(k 8 15 0xd37d2f8ae2e815ccdc4d9bca90f35174de9b0243ccc327e2b07a7ed302864377304db4421f8943f13029a8ac0d109cc0bdf49f922bc1e7e372fd386e5fe535158be7d4371cc1437d300127f8782e0d3ee9a24730502c4a6e6a1f424c93982d99487a5d2cccc42698c8a7cf0fdfc009f9f49e5f57169a8ac2d9b97dcd240559889014b33bc92fc85b0d7a96677da08424df4c2502809372fab9cc05239da1a0fd3354d)
(k 8 12 0xd614239a8ac4c95238280a0e9a929a60706a7e2b1311c14029580f709a9b8fc970c1a9f8dc075134c2b1b9ac287e2b1333c1cc3e5724560a238ecc6108ace66e4bae598953b049a8a20e0dcc60e4a59b4c0b07851cc079f9a8ac4c1bb98843eb99a8ac14a4250dcfa7ad31f8de3183c943f51071f4573f158982be48c884cf350ddcc73319582a48079de98a20e03cf43380466f60e4a0d74c4c698f5cc425481a0f29dd8dcd43d2b054d)))
(br 163
(br 115
(k 7 11 0x5f6cc1f47eae20864e61fa67601a3b8106a9a7d0fd31921cf265c770202cb26a213987d98173b159bae8bb3babcd66a1bb98897d2790a4137210420d0fc2cd4821e1b958983b9a8686e5f731dcac355905)
(br 143
(k 6 10 0xd18c1c3098cdd5c814298cb20dcfaaf92620789aae3e8dc9a0b07210bd9e0781cb29a6a0e592be1672472fa0161e6a63377303409572ee5c1f2fa140f0973034e659632b)
(k 7 12 0x7682e6e3042e1fa64a83c38404cc20808cc29f8b3333981e6a59c28482090c4872c97d10c1a0087cd4c9193f08444847cd0135af1ce54184c64ff17e6ec61176d370e6fa1a9f873bb0b9b8792abb0243c20808c62e6e56263784c7ddd0030a512f8690a1d2697d0c6095b190e4131e986f1440436cc208994413b510462d11044a8128dd8084a2098c4c6151173707)))
(k 7 11 0x3c20aba88851248a1fa61bc22c09986614fcec591583d0a1f9323f2b0fc3c94f4608920224b7c286f411bc7e92a231bd42b4903d34941c6f1b89b12076af648e5374c7e229b87845372b13)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch632 : ClosedState 0 238 (0x100040004000010000000000000000000000, 0x410411410010491118410000000000000000000000000) :=
(br 139
(br 158
(k 8 12 0xdcfa3b8a80587279f5647d53968eeaf0dc0099be838126f655dc47178c4335e2a1054434acde8ca1bb480802dea68c87cc80e591642a5e164a2558f0b2efda2ca7e79320cc04aaa65130512090705c8a0b8ccb712b205cab665b004ccbd449563c4c9dfb46e2ade8c8aa6946172d8b67d3104ca24f3e97b4e3d80534ccb62c55114332d84878aa2a2d86415552c9e2196d85a68553b878aa2a597d73)
(k 8 13 0x8d789a40d78a81f93b00b116b16499106bc45443b1f6bc56f42aa0455578a5bc542501c835e0a94a89b8598b01f169601e2ce6d601c4a03d7a88af736b00e6603a04c4117329375302eb24c95e01cb2174d24e7c58b21b9329a0edaa203a0fda6b688b328b0931609816661044c0b1d5b3eb688a19a0cc91a26859ad78a8058b01a9e06a69a8070aa682b9a8b0e932af17e4fae601c741daf116d770d457a5409cf8b1049f222152989))
(br 145
(br 158
(k 8 12 0x108249611c24142f43c0106e66467381095d0ee4225452123b82c5c287331828ae4d009ce159403d7424232661454290ce14211184223bb4b0141002c1071f405bd5700a0b9746613165d8b6169984918fae61e2e9cc772107ebd0f2325449025665b472f6543c118794cc8a8e80f012c8592548cff3cae198dcfa238fcfb4e5a02434514c8797a760420ff04f98107f4dea98dc23474d02c6e7d7345)
(br 168
(k 7 11 0x5c8a2148a961a0148a96144fcb73c4b288470d050faa26b455902e7e1445cdc1c4128801aa25e7f923201a5e2d3b05b7ad66a2e8028265004748cc1144248a0b41392328248b7afa04914ddcc3ca72780f2dc907f90fe5df3c07e4ec6b870edf49fda0157664878e9ea6487a29f88a02b58de99af0343a2e8748a5e0748d340e9a968167d730fbd15)
(br 152
(k 8 12 0x74457d0341e0162c85209143c85116643e20b0949d8529903e04441162c1e30949dbee483f94b8058b3b88ade0481f985293b0142a09415853b29094090b8e815dd3f3c050940aee12b58091d4284199008da733b45028781a128ea787b0cc051477051ac95f4051284ad61988c3c454c229d876996f15e4208b0614c12502bb8023794d144ca992b580902d14740f6616f091d4293239c086ade8b5e254de3a199cd14ec09050fbd)
(k 8 12 0x19e2f47439dea2879d80e0f6b004429f8683bcf2f43c740b4ee059e4c8b47e1e8aa20a43414a54ec4cde878e8bd0f2f4fa768a2a0250a450f148853b115bc5411398048a9321e3a2643d14bc45116ac088e914bcb41d61513708a7707400999cd143cec0480273450f0f444a4250388a1ed601a1d12884441d1283a8817070bcc222521284a0ed6104123a850026673450f3753))))
(br 151
(br 109
(br 150
(k 5 8 0x2c016789e5e2a11ac86146f58dcfa0e1196437068391621118d455340d11)
(k 8 13 0x38b6133909e4aae2bd02526b0781e6b530840f2339084590799cd8a24d278fc0f35a984207919cdd809520b08e725a134b73c1dcd8e5647d2388b811194434251c9ad4d5c12a98d43d1428a0413bdaf1dc24917ae2c4923916bcfc11c9f5f322a92a5d818b16c1e46722f40fe7ace46727f68ba45cf8b03c8c26a79085b199f88e9a7dc99b1515e7745f588e0d07e48d67707de846213b83c256b01e666b295313c01128e8461a2d853a397b7cccfee72d9b11))
(br 115
(k 7 12 0xf4b73605bd7362202c5a3f9b05b0a725dabcd63d538105a720b5342d869f8466f3c5b214e4c916fd49a0f56e966c5428d4804b2459441eb59454e94472557005a040225536b0170252ae6a14dcc391923724858b6b2a7163787a0b53350f)
(k 8 12 0x1bc0d108420211e08772105570058b1aaa88c3c289dc84441256c4cba0e536170a2a0a67f821f916724298e6c54221262e241c0d2a9f42bc39f49e4d888226e4fb01eae35a98e45908cd863571c90a639b27de18d61f878116b07a982337921aa14010f1bc020e3b8350d079f9f55c0111293344a078e47705cd84273538526c7310a99e89b08c02a62223ab876370051c56cc89354d65)))
(br 157
(br 115
(br 146
(k 5 9 0x15e10407f91d342435c5919c85201e953ed996cbcec09996d)
(br 158
(k 5 7 0xb42d4702e1c3b10664418b119f8c2fa02434990f00fbd07f9d81723474d)
(k 8 15 0xa451f5078fa761bdf43b077661443c765f94d08cf58105a61f50fe5441e22409ea0f511dbee480fe42937944ecbf29b9e1a82981289bc3401289026a23f50df4a670b9d86a1e7e1bd5e1a37842171ad7fa817af0250ade761d81266731322cfa924fcd43ef55c9905ca4118886a474d005f7d445c9abc521a2ba1cfa2e8cf2aaf4d3b890842d269a8babb03f67a6b1d71e0f7ad345b4920d285a2e041a72f169f934d434b3439320b16889f42d7586a05cf3f2bc996bbdf53b57a7d3b07d73c905a7e6a990f9b)))
(br 109
(k 7 12 0x15e8e070b68e460d55e19b589e42121b4ec1c170ddac8ca407f2514d99848da0e0ffa5b47230f2bc76290a4dcaf1485f95e9dab80f23390c4662783c8c6b370a26cd446331135e0f4d86a230ec1e667f98d1035e3f2be2423391366d2444a6cd4461d83ccca44c05c4a6c3f0cce46e67936277c099c8463536c49166d37815d)
(k 7 11 0x7e1faf4ed5c09390d66c4a9d98c6b078484db335292cd9e459faf445d998ce42aa489f1a0d51cc7321a8449e1622ecc6a7f360a6498cbd1f9a8521aa2ebe24631acd91672260a53c763b8ec4617e53481112bef55c1d86a1e9a059dd3e6c99118760f4d2553ce4293785)))
(br 163
(k 8 12 0x891309e720a0fcf472184042e6e1e05cdc1c3d0120a1389110ecee1ac49b21ac481e0272421893b2fca6817f50c431d70b8d4341ac0878dec10b866310c809d9f81d008483bc944b0be8621902703920f485171222ae1c85c6a1db3cb411c480b16cd82e25533d110132e1e8246a098bfa834058bf29a7d1f87a4a066c29a2d1f8b9dab8730902841130667e12ae0fcfa127a3e9ac3f6d3b082763d370f45)
(k 7 11 0x98881c1ed614c150a0b82e8ab20f3b04cf524829640e016548a02a4879c8761182e873e9c29a0f3b450440d079f83797e53445379f9dc287602e5f93b4d0edf47e4a12bea493f14c44fa167d629a25925f93b4d0557))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch649 : ClosedState 0 238 (0x1000040004000010000000000000000000000, 0x410411410110491118410000000000000000000000000) :=
(br 92
(br 139
(k 8 12 0x54760a63532153735cd7113e8af15149b80702bb854529b120ec0b154d3e825578a8aaaf12b58a4dd4c6f8169ff1902c5fcad7024512d0082c6c87aa9b82a508d249db19127cc55f70c31782aaebaf8598d0be657186874640917ed55447e942320fed85a68aa2a9643fe7b803aebe00b38bdf4e479864148a01088b20e4760fb2a8a23b6f0700a9624a88e42c9c94878291911eb03c24c68b41c288a43cdc718c8bc16789688f28b2368e54616946ab9a0e2c894aa2a82ed4de2c954160a010f02c512d11d771)
(br 133
(k 7 11 0x95543e1d168d6291ac05290704ad612914a55c14dd81245e10943a45710f4ce1144a6ff50bd90f01e3a4502c9454dc238280a1abe6f8bc49f33f9bef33ff584561c68ccfe46ef8a9e32fd5fb9527182abe678dd77d)
(k 8 14 0x2cae86a460917476091e8783d33fab2492290897cfa06865520b4d150f4762501f57389d83e726b0507c0a491bc920ea20740a22154144a6e228a23a2a82895345406838050d1daf8391a8691c35530d4ae769a3d888711ff8941d0f9a9b94b280587854dcbe1791a01f77d268220570d9229370146e0f82d5c555482d4d3594110541e5d32424dc192242d34752c151692c4a1f002fa8a2f8ba62428a8687b0580432227d012320b4d1d69)))
(br 84
(br 139
(k 8 10 0xaa98b211710b422720d21ea6078a222e2394b45100a685a2f3103a9a3273321c81139930dc2d08b8ec82888b8822732f161262a1e6b1ba2428824a8cbf288b887182c65ee02e5f94445783da4ee05eca5d34e48c21a88a2269cac85e371bd129a0e08214b28f87eaf4b827c99948ba88a26fabedee0f82d34008bf29c8897643134227dcf5e8d277392ecdc7d1b882220f9156d)
(br 133
(k 7 10 0x1d1f56475c38051f7f1f4bc1c12d183e5e1983a1f310c9f83e094bd462e35cbc761c668847433108f83f469e22cda660ec784a453110beab83a5d0ae7e1cbe80f7b71450c4fa1ca7a887237232d)
(br 145
(k 7 12 0x9329826a28764ce40a87ea3ea13cfa3f51430554c510f6d10cbd1ca783a11de87ab8113e8a87e11511441115c903c2b7a1483a1e13ddc5392ae2290a2a03abc7a5222842231d0f530ec2111879323b07a8b88ba16805621502a66da2111a29ca11a68e9c8fec072b93c577d07464ab8e512661125f957230ca69cab12e852392312cd672948e2a2ca3f8e239e5411197)
(k 8 15 0x1d8940a07c8c0a075100a2202ac80a470fcec6eae04a38a88b9b838721c48e4f299e817c9453c8c44531b4e276b20491c094f07a62213b570246d3b084f43d14a4198ba140a1368c1d90d35b4740702446072901c461e378763923851f47e079ac8c95043f0bdf49e01f26a6026651621571c87d048fedb43923eb17a6d08ce447942790e4f1fdab9b7243914286da1c848d60502ce48d3514540ec46b20f7108f4a25024421e0f82d3d5c0dd347c012d650010f07c45c4470c4328b3f07c8e122357410b40f0f8474621571d4b))))
(br 60
(br 180
(k 7 13 0x7078138388a7a0f0fc8dc1e83965c62c5f498dc59712300ee212dc64c4b0b28a75164464e721194c547f742258715903ba88a2a118649dfc2289cdc0a9b845150549ce48c4b24c543927194d04a054d1f8dc1988514a40948d347e129b90a118fc95041ec5884172791a28a8863f0948c121b835941fc5884468a048ea5825a522ccc3727918fa4f210dc253f197557)
(k 8 13 0x28873320a4e42410c48e5dc37530e40291884d22725b885369259f429a649dc404298e5a496274d0f2241ac48d20c88c9ce534211abe8ca07c15d402cc9dc9dc564390dca4289080a1da57501aee536909a72458fe2f6d3305e6e024e5129a324e0e2f80a6e1b8128a52074d446228ee091d4f0748abe29ccc42229abeb48520968c330148a42a52f4f0da66210a4d5f5d4351dc51115df243510a9a79f409374b57))
(br 139
(k 7 10 0x1aca2238b211d7390010f1501e1a0751056242d4f93e16010540e11169894e4d19399900f123714451072c845c62c6b448dc290a404295908b8816170f8ff20bac92a6b15034161f0449a0fb027a4b5470f3923)
(k 8 12 0x164590d07ae8ae120e4a62246038840d2791822531d6a2e2028e23f0d1450ca6ae378b6500432214580a370a4e48c03a883c23850fc6b079192a0872532640f8b3f26516210902e4f57084dc772991ce48d1454091c4a6b21b94c5438a08743c4d13d3e1f451c4530791852123f4128c234d00824755d2c1d0e41b8e48c8d210f1245434298341ee20687ce5641885954320a4a2e3d61c8fec1c189f8169fa701b1a0b873840dc95e84920d3b881e25371f8c83ea34f570ba62212d75)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch660 : ClosedState 0 238 (0x100002040004000010000000000000000000000, 0x410411411110491118410000000000000000000000000) :=
(br 92
(k 7 11 0x1e3b11c3b07ada880f1303d4425229d9e84a490aa240ac60143ca21948a1e12914ecf40f9d8aa8e12014c1515b114d412e08148a7a0e88e0a451544c27dcac4504a45bb09497460f0f9a91207ecb184aa595a2c4b6b07426451148e55d90f09371441333848d4492a89225a901f1edb55c69e812352f7d)
(br 108
(k 8 12 0x48427a095ac257708ad21e1dc7ca4d4289dd2452c61170c6328e494a19f50ee6a521198c7a095acee22878a4d6f61c0948ceec670a881291b18f43d19892422351bd1dd16290c2322490a8c491a1e945243d2553111144a02962290cd244c1a68c8c958c2509862767a1085a61c90948b860ec7c6631109486119198852545c4249148c293105212248a58c1d1852544cc0e8ee8a1e07d14a4d4fc2502992f52499c1f0e87e92c2a20f91424148f896922992914f4490e8940f45352b)
(br 84
(br 123
(k 6 8 0x220bbe8c60761db4cc6b124540f4123076520f45512a2624482e7e3701fe5632881e7a2232225f43d4f0542e7e364fc0f3d118b)
(k 8 16 0xb1249188a24510421e1208c442115494b0691f88cbc2408cbc252c47248242a89511d02e422300eca45cfccc091f0773409b1026342313c851e8c3310856217b0554512232f0323e144cc518f118524919171441a5fd1e7c47170f9088898a21ca423e2223ac83a1bb5c2313d47247c517d2f050e5690ccfc4f234113c0f3f090c92f0522d1e313f28c8e172791a8864a8fa8ece50f458571e28908a23b313d45))
(br 76
(br 180
(k 6 10 0x20a28943d02a48b6092088a253dd24f4ac04cf93ccc09089eefa1ed381255370f53c84251144b8631949885545a4824496308ae2134123116b60f9e825114104a223f6319)
(k 8 15 0x8a07928049067e2ccc29288ee29991a41f298b31082637713d448457a2c1d0f092094ec6460ffdc6d8259a8d104a47c3a2524d38c80528826253d0a427dcac449483a230f08bc20f2b351140a0133f166631022a6299b9089f178893c8b37230ee8a89350aa2df707d1a3ed486a5bb62f112a2411acf95cb9ea10948661910a483ff50948a058b5b0944906954ac45310343e3209909e83ff343a098c6192a242b1487e1e8a6a2892c53458ac142b1307d0f15b4a282d452909e9))
(k 7 13 0x8c6620909126a0248489357d22cdc16fb8058b5b05bee12412248a6a56239548f094c4420f89464f4550c425230b0c4429ec612c8b92f5114a4242522845c92fe874211183a13128cd3a0853239593c01513ee5644be84a4502c5ad80695c7884327a0743e45c90428e45f50cc42521208c327e09894dce370a7b1813128b82416d3a28a2298941abd9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch667 : ClosedState 0 238 (0x100000040004000010000000000000000000000, 0x410411411112491118410000000000000000000000000) :=
(br 145
(br 108
(k 8 13 0x11ddc470f8523110e61c91c288e129a0e4a6e6211248d7c130940f1d9de148dc423924530a250de120a562184642090286a5f1bc8e12261a2f85a492b0982b38c28760d07af918321d94c729a5f1dc1e07b78a6f44b1ec3c52078b5bcac246f438520f5f214acd474730bee61ec3ce65612388ac2b090ec265be8c3e1abe46379acee29004f6a90f034170e0f8a7bd2987af8297f4385299e52b3545)
(br 92
(k 7 11 0x5307c8c014b006141f0fa2b0a3daf98c4c0fa982c1423898fa2b850ac051d878a40409958dc7c240517c7a2111c3e122614cee0a151f4b15f09850d06ec60aa24026a378a49a7d0bcdc2474372f84d0b54ed8372dab192fa5f2f45)
(br 84
(k 8 13 0x77970a592620ec244a299c46e26da3b814533183ebe264225ddc5e8debc761e4611c4c0f37cb88e853b10a6305c3c4ca4e10bb07ca5cdc93020f03cc6de0a561bc460223848030a0c666471100928330c949244d890480f9150dc292b011341082a31349e336d1f49e4d2117c821c9e958991e2786f3b3243df4cc11ce43c0f3b2b09084e52c42a9a724287cec8d140dc2c0244928384537a3cac5f2137dba32264481e0783e4542e01229181e0117c0f3735cacbc2d8de661e199c88ab11f05295cf1786e2b6fcd4d091d)
(br 76
(br 204
(k 7 12 0x13118450ea79f4d445034f4229c8ac1e82078acd4c74a1e825228167e1c9f042de4571a73e844229a86a829ea629c9e02118fa2b354521426225a0d446190f05a6a1929088cd209143a1e3919a664122874a53c8b7d0a40d052b09)
(k 8 13 0x25dc7f20f024dc1d228941b8499c58ee459bc24c40f2f5bcbd3e8449eee42098bda71b848c8f531bb95e1d0f21411af459a2e208af43ce48c09d7827df6649fe1143b337a1e1676c5eb7968fa12526a06a090a44c0a1a1dd70c6092902414090244c09050d0d4123bee560162c11225f435370d48257321a889357d2a4ac22ee3e93c1aa79576c7d089784a4502cfa985e04c367c42869143a229bc7d3c6e5186b569f17be81f0efb9f5b62f2b0997))
(k 7 11 0x104450e9a86a0f87464240d49feee209dcd6a6114d48b0a4ef9207a98497e53c074cc244c88aa61e77357d00522bbe781d09229c8d61abbc480a098943ade1a88d154d7c4514821536b370822645028821d9903ade4502bb82e0744c4b760eb786a8a2f82a987f9378a4820d1f5147b1d092b)))))
(br 151
(br 115
(k 7 12 0x22c3d2b0c27a09208125b20c582d27d59863c254294a4f078484a826627b758227b0989f8823580ddd3d2b2949e5b0fa4fdd4111c9ec2421096cbe3d731330410959829a126ea0886be0450fba43a389a459ca1b08824a2faac41dd02c3ec29e46158743e7d0b49e16ed8022dab1f4bf745f3e935cc491487a771483cfcf72b2f81a0b87c135)
(br 103
(k 8 14 0x282634161088c049e04c7e2a05190462a010fc4612084a5920a04dbc23090ac165eac110288229093dcc60489e026b56209787e6f0884f158ffd43f4113c313f2909052120bd204c462a31808020a35f248213cc4a427677407192290902959f4631a824dc0504a6b9821131348c10898a22b071448c04288384c472783c8c5407a681c2b1311cc60f3f22c1e6f370914c563248cbc02108ac4f234d05610ac220987f24708c6ade1181c27afea1f9ae0e1304cd4a42303a4853158384c390691c610f234dc1)
(br 109
(br 84
(k 6 9 0x9454e50c8944465010482a090c442318c86f37319580838de148ac241e884ac042a260f8041f0ff8c64f8d01e22014903c942d4723)
(k 8 12 0xa67d0c77656278ac8c533e8ac4c53094ac0995808242b02485bcdc21148560090899262523054121986404fc010486ede4989427a99c918462b1086e32262a82c9e0103464fe87643104b765639e9c64214c892560e1bc84093795898f5279f8e40f252326481af2eca41e27b6c4f07cfb78acd415838224f2313252772986ede379589cb80e13c847225230246f71438429e263884a7a84aa603764594c24227fd21c8a400908644c46004c466279181f01193fd9dd))
(k 8 13 0x130f80213084230f1fcd886add318de34078087dbc37319282635470fa377318d84159184c7f824fb034fa05d08262502b986e47618f1dc050f0163cc11f816342b0fc0a1e66a34346137318c31f2a3048caf13046012a95829b261609fa388e373192e48c909003ae0e1b8c21e7e0958c122602403ba0f805ccd4a411848026a298dd6a2a82c3343b23b88e1206c6b6c130280a13b2e611c8c0d2989e081f37614d))))
(br 157
(br 115
(k 7 13 0x9882463e81344a090253b66a012dd311c299418b3f1044a05a785c8f6407a0fd98b0021d339450c513d313f1341405298ec4a05a785c8d84189f88c3f7a8a31e9f9487e926b821f49a5f13118fa4d3573)
(br 109
(k 7 12 0x1e4a4609604de893509e579f9a8988b251441c47078730a1b83c948c3907e6619991189819250381e1d8e614852385e1e4a460fc640f1c91898fed8410e2c57a1cc92814a89be141c1cc28854ca541fe3f084016b6f238de470f252303c3f17c7e33321c83cde252313d9)
(k 7 10 0x30c6349230267e6a09426da8b0c65e8782918513f0a60eda210fc256335c9a3a463fb610fc6f029087e27e5920b161c84707ca828948f642f8265112a6838147e5890a05472140a1c8fc3d244a47821bca225070be4a46268984a2f98e943b6196634372f858fa4d530573)))
(br 163
(br 115
(k 6 12 0x1202d840113f75820b93d84c4f4159bcee03cadcc3f15e09e9a80903d04cc85048c2dd412105e0d0fc209fd5b6c5f47bac13502dcc4c8b144c4427305)
(k 8 14 0x1f61609d81e1f129e8de289bc0405805bc3e1dd70a23a2e00fd0e87cad8c941c2896584d90fe592121f8247fe024166600213bac100584c44204b9eb812319446ec22e0acbdc9090f0505c22044090fd445d8414584ff04cc03cfc6ec20173fa361c9190640d3183f65ba0fb5c1f04876a2631702c2e410f612b36463dd01abf82158227d0ed36248940b5c471ff8945f208782f511737612118c3587e34eebe0973130dd12448246e07a020907c9f812fa87dd07ade097335))
(k 8 11 0xf46f428944512704ec324240f96160a89f8de493040224878e92a1db78c1490f8503e7a354507cc10f2523304211fb788d4d209bc89608fcde92a224b74c64a0e08c1f8d184c64a30c7e481f3b145152a44b7fa9121f03f1a3fab2947983e5b27fba1fa243f7fc12951ae618cac511107fd7f7180b0a48a61586409abd92adb2e60ef245615bfa2704430ac3c15cb9d809d937614d05)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch684 : ClosedState 0 238 (0x40004000010000000000000000000000, 0x410411511110491118410000000000000000000000000) :=
(br 128
(br 158
(k 8 11 0x99e83a462a0acf4318a91ba8561043a1715232717c7e0121bae562d08c4e194d4b02b3d11ba80d31958469a0496a580a807940dd708d34ac9eac038069de64f0224e3203845a76b88cf82eb4819690f67868d22767838090d09c04ac1935d4f3e23d3ba099740f1344c542d394449a960b44308c3d35a426848552c7427a580795a59f8335911fca221b45535a5140741cac4f2d1be8ff70c63fd73f288ba85f11804540e02fca025647bdc1f0f4a58f17e511023ca5a05e3c3b3307a2e3216d043a1e8b958821d234d2761)
(br 150
(k 8 14 0x7704d3577591dc1c26a59d4ac03a580e0d75288a49922d32650e83832ea359c48c54451c5d48e01cd6823d048698cac071323891f58469a2a1d51c1d57c823d8d4c82434c65757b2046ef9e0a62c8b71d10465ccf074a223d2259ae0d7513e9617e7dd65caf741d7ae1c4b4d01431a5daca2d222974ee47a8ba92c0ba2846056508d04a4444f088869a18c1c6b3891ec8a80e150e85205450159407752b61)
(k 7 12 0x411391e88a81e0704544114be90442d08b48ec110383d2c23156111697b20149c24809765a7d26a584e0067d2c2709cec273d00da90081a32229067cfd2fa7741d138143d4551429653b401ab273d0341e630049c208681a4e168058e852f643d0ed941ea08f53d451511c630051d043b07a28c60f1d4b0ca414b0145405f9404ec4535c2f9d93d27612b)))
(br 108
(k 8 12 0x3cf41d709dba8ea092e8163a07a283baed23d49a0a098114907a92474d0508d1454132284645f524846134d4b01a2f871aee6be1748a122e8275cac24856731d0ac7a8af61cfb45d2b3b01d0a84b981d092b47174b6238497c3535a4e41aaf85f4b135a41c1d5cc6abe711501c3189b2805a18357c13129e816776375111945d752286a75990c6ca06a1baeeb1a32876ea450b2b89)
(k 7 10 0x3a9b86e9789679fc3a9b968ca692b07e321fe780080e3296693f7f0333aa584ad27e349d4dcb4448dd940916b25a4af7409814130ea58be11751aebed27208f6eebaf845d62405044a40c8ea581204868023ad21691205070160a0f874243c1911753773)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed5 : ClosedState 0 238 (0x40004000010000000000000000000000, 0x10010491118410000000000000000000000000) :=
(br 160
(br 139
(br 108
branch32
(br 140
branch43
(br 156
branch54
(br 84
branch62
branch68))))
(br 133
(br 108
branch91
branch96)
(br 115
(br 140
branch112
branch127)
(br 121
branch139
(br 103
branch162
branch177)))))
(br 154
(br 156
branch195
(br 152
(br 115
branch211
branch220)
(br 144
(br 92
branch236
(br 84
branch240
(br 172
branch244
branch253)))
(br 128
(br 172
branch266
branch275)
branch289))))
(br 172
(br 139
(br 156
branch303
(br 108
branch315
(br 144
branch323
branch339)))
(br 133
(br 144
branch356
branch366)
(br 115
(br 144
branch382
branch396)
(br 121
(br 140
branch410
(br 144
branch418
branch425))
(br 109
branch438
branch451)))))
(br 166
(br 156
(br 139
branch466
branch476)
(br 140
(br 139
branch492
(br 115
branch506
branch515))
(br 144
branch531
(br 152
branch545
branch562))))
(br 178
(br 156
branch566
(br 140
(br 139
branch583
branch591)
branch603))
(br 156
(br 139
branch609
branch616)
(br 140
branch632
(br 144
branch649
(br 152
(br 133
branch660
branch667)
branch684)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch689 : ClosedState 0 238 (0x400000140004080000010000000000000000000, 0x10010491118410010000000000000000000000) :=
(br 87
(br 134
(k 7 10 0x5b8bed566a86223e68e1d8455fb843ab608434b61d52e5830e5603f36e01a354f560fd0c0e69c12540fe8345f68d4f7910cd24f0a34bd5146970ec2ae37edc11fdf1c4121a5d59ced5614d)
(br 85
(k 8 13 0xb923441c098e6752a8b083f9090bb4d3ca892f3238a5507036e961e50295389c27127c92f5e4899fd41c0c14839ac36048ae813cb5a59f8bf09050245115a050cf54a9735e248154c830312c92a23bcf3767100cab2b6e7292c49258a636af38a56e6041c530243f92b01c97023ca88954083906ddac9c510db944d06c54061119dcaf38e14c6d022a4923695510256e22388195ee43ccc8cd955140844210300d5d2c7f09cba03870d69)
(br 113
(k 6 10 0x5b828dcb0adcae0e0d8e10da08385406cacf2574151a59f80c3792455bcb1d28f27e14ca20e152bb095e7b0300c6b57bc8a20338a5403af07b769)
(k 8 14 0x6b13174d6433f2bcd6408c6d6af07a19386f9106431fd9e4078a5065f1c41b906897415190d2c1c0d2582821a58982a6b219f8490183ee45c83d05ea434b07034960a2541eaf00e25c7068de979286408c6d62610c3d5f724f4a04c0ad293a088127029027e864cae4a22da8d4c4351a591a3f19c0fb6101f6492652e95041c6100fda56710c6f1fc81fa9701e6c5301bce380e52a08c287721fa5b48d87b51b48241fee497460e138ce3fdc99aa34b074101c5b9441cad069593857b93381e790d694391))))
(br 90
(k 8 13 0xea3a80ec5061d644421a0ffacd05048bf86244141222c6a120762029aed5552f8d595ab30c4b13e683df4c89029b8b1a8293f43418a2c360b06f20f35a0a1d414136204c187b558484b91050d57334af1ff40fb0a9d424cd19ab71e66814693a9ec24ce2c553d80a2581f356d863616d1f5a5d00e030939312f0c4862fa348d67c84806070ccb62a348d4b94d83c48a20f974df201827545e6f053fe8be8d0a95c1b860281c070693896b902435a491098246f8d75cd4d)
(br 99
(k 8 15 0x15b82b6ea459d43a92f04925b16c863a82d6bc8ad30c48ea0ac312cad75c12b21c25e09ea0b5aae1d56c2ad0f8c755b20d6d8862356242109617f070b93a92de45782184acff120ada2ea03c481825b48ab875394a69d575c157a312c4e55ba88613bb9d51c799ee1c0e622e91d47522c4db8700abf56562ac15e40bed56125582abd68684b06982ae262ade4090f027820957691561a4e639561216d466f96a8ee9546dce080f2366fa4614683fcab25d87540797586e6241c070485b19bae08185d313d81a862b57f82cd75054d)
(br 97
(k 6 10 0x4481ff090989a0fd0ac661301d584e0289c2426f61581fa0cc62125e2ad35ed7c1a89cea8e31037e6baaf9ed36341aaa5272bad09cc554a32ea944783814ea562e988260335a9)
(br 91
(k 6 8 0x552ac3feae536a41126c68ca52b34a38f2d838f6a952a345b0375c119442529fc1c6a9595cff061ff582cd4d61)
(k 8 15 0x5880746024cc098962e9444258271637bad2a681ff0253145f994a52baeb8894a8f6d94b56d74d00696075580e4b4e0ac4c0974b82ea061884af9788b69138eeea01afbd84e1304e1b1309d34540513c188f1307014f61312ab81217c4b4b82269ff40d840288862139586c1d5401894752b3046e944588c78d443520c6a4752a986c4057d5097b61831d4aaa9026c12b2bb0d181153998d71efcc44a904d3988032ba0c6c413a959527b1280a570931d52f0cf91440a89559ff431cd614d1f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch698 : ClosedState 0 238 (0x400000140006000000010000000000000000000, 0x10010491118490010000000000000000000000) :=
(br 99
(br 152
(k 7 10 0x3e1274ddcb813ea133eb8a7a26378470f36c3225a38d84b489603f5b76ac30a7441b136ce522ee5deab94b09070278a136f5672901a329f3d66d2c2412f4fab3e1299d849b19013f)
(br 82
(k 7 11 0x96048c832db09656ea7a31434618643e241aad4860d2b0343cf44c1b35847bb5687804bca584c5d0f0d690a435ad4861256618260c1910eac40e2ed8d63d2643edc349c615bb0cdb5580fdb7b5235326103ddb55dadbe38b98103edc558656bd240a6ee52c24ab12ca20fd618cdb7198907)
(k 8 13 0x1c016b01d0d061a20f914e5da4d12709c3d131a44e1e1a2381b3f331aac88103c1947d127830618997204895b912a35e448bb97b70f0b7a743daa98fec6b04e2c3f5b9481fda5d4c07ec4adc3f441e846913826270d3521e1a099a24f063499a7eb233ae4eb9b03e4099722584b503404c3a20efe0247a6a0346496009e898c731d2f763d5ca58976a8cc48381283314345f012701c1a308d56693f46404fcac034ff158620c1a3212098a6b704b483356af8d68339219380735cf80e6b193f0179)))
(br 95
(br 78
(k 7 11 0x1650620c9c8313c504e5d0d418278d09a6e187e071a56401fa8e96270d418570718b6e0f27162aed29a1250a9cab6d93fea74d04cb20704e0f3483038d2073144d362e24690981b6912c4c3f65b84f720981c12b71e4ae7e979a12c1c4e13025a4e414839a47fc96f4e4e1301cd21357e5011c451973c80f45cb9e44b71b708e12511dd74511b690a26f3b8787677692711)
(k 7 12 0x4f425abc3fb2e0049c0113950024e078301cdb6189ab84d00cb8b201006552e1fd09e0c07005a55c6c5501caf3e44824111ec26121fd044120fd61099290d838a207f46da44e02660a20e229f01ca15b8996ed202420f6228909c2584599f06c2ba586cfc07f46da40fe938098836314ac09579f0121fb1aa12c3fb569b9ae50135))
(br 97
(k 8 15 0x235520536e0cc683866038c884fc04092583c0f060fd4a56210996955330fc0969195d1250600b6d860043fa07eb0e94ac6d81fa17d6936843fd5ab0c02665ab0d52078f404d40f6c51a290fcf2b76f012103c99d08a9328d5bc495a1219a370c149bcfc5b19db8671a0232264f80f790111c02009998607e80694ac5b9e404d41aa38662a19e184401fa330f47090d41e2ecf28e33b7011927)
(br 96
(k 8 13 0x14e1914e1253c48fe5c6f12c3c0f9b0ef5e9b0d5361e0f9054270fc5274891f83e409808fc5d4184836358997eb7f09c260989c270f012c8b2011ca024e1999d74331307061808d8649e0f448329daa025e61ad4131381b35e89f8096a139767e0212c1cba30a344e265c008982609809f91a4f8a560382a0906c05a45b18856298a77ec31b012701c212ecac04fde4691f801071bd2d244a006ee0c10867d46a8d864420d885ec0935971357)
(k 7 10 0x883ffb84464270fd6e974e020985b8c8093aa861110fcd20f4ac36266690c9c31108d4211b07010fc895a8385d0db48360e22064564e14c1c4e26d5e32ab3f1b01550a55b9381c04db09e940703ccdbb13b71900401271ab420113618349)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch706 : ClosedState 0 238 (0x400000140004000000010000000000000000000, 0x1001049111a490010000000000000000000000) :=
(br 121
(br 95
(k 8 13 0xb7468895225064671b12308083812e1fd19ac9025357ab848db48572884b0c1996cac2557013f152c6671258407418b66159024c3aa36008035e7506d64cc795b8368bcd17f4695bad98cb7468ea59e50251b16a96716492c2324f81232611341b52013105134220246402622a8d8091906634aa728095938c24f987ac1b0281a1e255641b02072f2040e2387a6889029495202ac90613760d0b3aa238c3ce9b1a5ca341a0292eec954d9e8095805048c80d05a9008ea778d790c28d6f0de96510d848d23d015735)
(br 97
(k 8 12 0x70f4627e02962392c8307e9066603cac0f3f03b38ce5b1e856210701030aa7b0ac042951d54032b0e1ec0c1c092ca340c8c6ec052c0540e644b2499c0fdb3407c2432b0ce49bb38c58026af2669244a8c46a8bcd671546306318646a8f520a008f62380ecf3e5514e47cc380988776700806075b83c3979990ee239232009a83ba3924cf567b1de7c11048c8f210d9c1eee3381fb0eaa0c55e4379012b27)
(k 8 12 0x15648d0c85f4e06234144e2200a78a901406518d1fd841ca902b070306d458444015500c00c38760339270c30e7299ea4141161bd5615ba88c100ad6ec72060f069201d6c3123421b15b2519a0a552c4a72f51adb38310c8840c0d8c415651c7b1e836ea03cce07465907206271166706c572b5279051106fd0f0fcc1089be5442d4ae067a0fd3547e0a00c441ba16707490141388a1ccd60ea95811050e41c513b938d8a9258281c4e3266b0d4257358317e47d501cc42b12d5cd4692840c3d4b21019f)))
(br 97
(br 139
(br 107
(k 6 10 0x2f978be0ffa781f77018d43be095bd8131e58aee573e2487c62aa1ae1c72071addc03409dd2e443b96e260348a596e0e04adc4f77b11dc12031f19)
(k 8 13 0xacf2071bce400bc80e578f877472e81e64645d0f8b5bb4c838f281053101407d13f8060f03a681e0528c3f607abc0c5b39799103e1e3c8323f5e5612258060e3106462896b75e87fef20681013501c077f01f449a3b9bd02352afa5e644192bd2a0200a54010712a0296bf901f1a917517c635680bc95a19a22f4c807d101dfe442dc041cc43590c430501487d3220041cba0599791dc0e1f01c3ebf90f40a5d21cee1e1f7510c1595087c20a23a8cbaad6b792b55))
(br 145
(br 131
(k 6 9 0xa8480cc41c848c8963903d562c339ec04845322d536e0f344334d01d2afe0722458673d80909164c8c8486fc32bc07dcc8082499059179)
(br 147
(k 6 8 0x55e238786218abcf6323e07c3d64e10780780bc9a922192ec0553928601fa1fc127cf76a152bc5b124979a7bbb0c42a7b790121)
(k 8 12 0x15219092c8b2922dc31791d9bc84b25891c24044d2b87ef26f1e5dcb20ff0237932f59b573d1528e1e13223a90c1ae686b621aa3ac8021f378021fb12f4ef079bd2c357947090861e2666cdeae33562b25ba1ca9763d26cdeae0f2ca580957a91541c590979aa9090fd6e86f3220a0f87a5187d88152b83c39791903cf26a8e1de77573d153461f223a88e320f83ea3798b11c47a3915512b625d8a67757079860179910f33e1900a38ee952b83c0f796f2113)))
(br 147
(k 7 11 0x62abce205792bd027133ab896134d1226607e84c3e1c4ae4dc15af49083e5ca2483133300fd490987c8437b889589b99101f8a316f6e4e9710142a0f84bc8ccc80f38cb90297638ae2fbdc52f419e979351bcc77a87abc4a83f47045ab06541eaf12296670784c3feb2e1120ff95578dfda37e886f07fde8878f8a306540987c977643c5578bb6f05792b)
(k 7 12 0x707c0f061eae8592ee46646f2264634ee094b12c831e8c899409ec889177234f4840492e796b31c6f9dc54b1ea6f092f714f4ac4c091a2099b02604796f29881571bca6f3d3220990c132c9bc95579bd3f31a09a44dfa201c3f76a63795f122452eec24ac1583f02126a33a349266c885517cd9d2a66f711541248d4c483ea9139905))))
(br 133
(br 91
(k 8 12 0x548b64396c6c07ea95a67c3e06420373ea6db468734a16236a62d99e3405022c7298da8d283aa89660816a468cda044b029591a615119a7f0553070149aa35716afe189ecb62e736a53425d73324b21b13351254aaed44bc1a303910071b00e22063396d2e7c0300d860e16e2586972227c32062f4ec36715ce285b03891f5916cf62ab6e6407e9ed4c072c80e7613a503e07449d89626c20b9310ffb08b63207e8066e6646a2b4b03d28d50c8fa1c726f7b0383)
(k 7 13 0x2a93c23accf8a301564032d5dd361be6060d2c25e18979933972a25ca5c4837cd386f94db501fe29e949a6f933487aa55050719c030243fe894b20c9a0305871fc9b532200c9a420a636d20c83671090ed738a066d92a07123d93403239782ac9227b831f))
(k 7 10 0xb9690f56c48e3b94ce61a8c63720e4a3d8f63d972397281fd030131078300e0191002190383430aca1015e4e52ba50620afe3d8050731218561915830e5310700e6243791ca0e432b0155))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch719 : ClosedState 0 238 (0x400000042005000000010000000000000000000, 0x10010591118410010000000000000000000000) :=
(br 97
(br 152
(k 6 13 0x1194a67048280267030844c2d918010e9c40c96131ff89613a50782603670ff80e136b0035b339080e1beece2d9058b79)
(br 172
(k 7 11 0x1b81c636b0ece49c66b38285b274181c630506eb60718c1464c507472038f6f80ac667321bc4c6f0508ec69f03210495101838c60a2356c6349138b18a6b270024e4b81839be63052b)
(k 8 14 0x11826279f04c4ec60781e03b54d04f6a632d04c4e05018462a0f2f0472a0280c4e133900c45884e44c7fe4180c418f6649e942d35cbd9c8b04c843f444b13814d743e880513ea978962702cf98cac050989cd568978050181cc403809ec86d4210c81c2b2763b70562d0507506460789892830983cd86e15818727e4188307ece47a06464180c1c00888239220ce47a0f991180f972b27b9)))
(br 96
(k 8 13 0x20c4298d24020e2f106ea0d9380328a48310301071105b0700c6e5cac41d380e5e005060e573653a1c29d6c0d065e0968e490090e4b8323124023b92d6c4c8331c62b64e222d8042383728960516c075411c180a030e578a0b6262723414441d46c4201754bd46b6061624a6ac6ad86f91f92e71b92fc7b2dcbeaa4838560981484040d938d5975f83c1bc8ce09a3962923a872088e65c8e0c2deaa1c042d80754073a8d952472d8048432009887fc3f0384dac4b79a9c3287c3094960502696751b09201071fc58015b217957)
(br 91
(br 152
(k 7 12 0x236302d23636fc92e051281c263f2bed847716c0c21510d8fc6f0b784af5123b929401d294c5fe52bc9aa71096b584613c9f83ff12a6f85a5128a238a5c144ac247160b4050980c374ac62880c26255b067ae0f00c274a25617505aea3f67)
(k 7 12 0x22c1b9c5d6fd3a07e5ace08935d4113acee28099d5dc722211814b4158b7160f6e3aa8cd5110cc0a5a1be4c73aa2f541de58c26dbda9062b0c60ff1e8380707f9bc753d2d9b0720fc9c41c2303c190607a104f063183bc831cb8395803a91dc9c019458c1c4411b883d312148c231b0fe84e1bc374a47061ec9c6323332db9))
(k 8 11 0x254dd282702bd988a5a323832943f3330c8c74086ded5365aa5c973f0cc9cc55896b2e4772028c456018947f1625ae4978b235715c571730e0e561841c646691d46ae2bc3918e8096e11e29be3d88c4b8b1e314ac473a005e48f4d158124706d4c265f36089b638c03b1d506e9cbe5c3f11e2dc8774b3a80625331ec26360480c643911c7fe45eb9a4612523571ed528d1527bd700c03a93d8271bab62a3023ae0191c4e01928574b13d5066260300c94078da72f635b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch726 : ClosedState 0 238 (0x400000040005000000010000000000000000000, 0x10010593118410010000000000000000000000) :=
(br 103
(br 152
(br 133
(k 7 11 0x2544a1b4883e49184bc00cc4323ecf021849508c956cbc6902b3ce8015ed847b671f1ed243b9280c77235b8315632248ab9900de56c3100c64463f4e6f9bfd30ee20bd6c5b51c8819528965eb6361dd6c8c4c10e94a5a391319842968c622fb872ad9c08c3fe5504c94bc091f94c531338a76ac1787f4d5b136e1c4e84e542fbaba55bad)
(k 7 13 0x244aa16c4d0c218527140988285b0f8c89848a7315186631d7334b6a3244f521add6d2801a709a0cd403ec91a31310d462469556b45b831ff838611342552d3ad9794a25ad0eeb654a95860c874898477aee64eeb62646249bd720d16c122308e2c5b4b0684b239d2f01f09a77112c464592c26b40180ade12ce16cbb1a88e8d2c6b1dc646a230d1369))
(br 160
(br 133
(k 6 9 0xad1119c3c37039228611a45ae040f16c6c5486b5af98b3a00c3f2375f80e3722c46d60f00c6e5c1bcca2c46018de2c181b110782d517916c3e4a8886c0c910771)
(k 7 14 0x710e41eb63783d0c0d83d0cfc1680604c0888c65e4da04a2190093e4c45b8b65e83972b0d85b3151c88aa2196e053a1ba5edc07c894406e2d20e1c41c062b0b72ec583231541a04abc4625cc41c361fd034310733004009883835ac0704b8a038965cbcaf1187ec1103ce86f6eb6568bc225ba68b48125edc343583edc050c03f4020e090050c371c81f81c5238327))
(br 168
(k 8 15 0x189688683130ac8c9107f2371ca5e2c5b41a552f321b0135a5f41a5cac8f4d01fe07d968be6314c12b75b2f070d49a098081e050144cb7430d03425a76b4a33b898b6be0cdbbc8be562f84d6e9a068b74b5b2f07254ad430280ee2352d690e20e8301dd3ab74b5a5f0724532350d0d45b1b837915b4aa30681306560f9ae03d389d0741eaad9782609a0e3c07ec26b65e9a2487c91ad2d75)
(br 104
(k 7 11 0x131fa18032f159185e2d8934a770188ba82f088ada4114310e56539783db82dc050c1a4e219328b1a868984bb72f84ce5458341fe296b4be13d52dcbe1307d9ae4583497aa18d3978395a1aab607622969e8c37c9326aa4d288837991a8682d83cca2c5b1b2f7579)
(br 184
(k 7 14 0x12cebaa2b00f3212c1c3dea8295cb839270941c0a3f0041a2d9104e13390770987e754326a8cc325e1107990960e0882958022d35df06407029585634888d77edc3b93a659201e864e3a829585646168448308a59d421a0c9c0a1a8982683230d8fc5)
(k 7 13 0x715b7517ce21317c26d21a24df8835b1c4261bbe3385a870d04ce212c1bae281a0d8dce2ea5387fa1fe5ca0484e2c3b8ad324e130d22c5604d6c6dd7565c010e2a3310cd387583034eb0213d5df3942a8fb383ed50d00623770d84ce20d1dce2418d8fbae280712988641f27b72f))))))
(br 133
(br 97
(br 152
(k 6 9 0x2e4522652cf4e31ea481e81849547c5b0c8b15b21118b61ab56b74a2db4c889896158ab320a134881f991a8ac0d9c4b0cf22338ccc89605019584b77019a8961f2383)
(k 8 12 0xa548b6a99ddf0ac09352f00f9904c84052b979f00b3233924846ac637924039481415a59ec885e3e042f26e0f828f4210f13037991abc96adf2b07cbc0f4d839b2a43e21dab3a04c867c214cb1bc9322368826839f318883d41c79073eb52b26d6a9a3389b0608c6b4e04c27547cbf1415b381e8190a48665f01c5179713382b4b3d910847c1f12c060f970193724cc88f144bb583b9))
(br 91
(k 8 12 0x6e35a32dd79721e2b66c29b9071345ac509ab6b5b93d0df25684f542933dc85a4d0d523467aae036f22b12d5e94b92b8bf62038b64a0ad6d2e94441e81e6c072d4b67b720f426b6ae9aaa2587a065695a3caf81d88675714407722212c0f22a9a326c071edc87aae9a425fa74bf06e5e7cb14e8063c8ac22ef3eb5c507613530551b1abc935dc5b360cd77195503f43c8ad2d620716d281e079586c46f77203c46137b1b63b84d334ab667555783)
(k 8 11 0x550b92bd2a58f6672d8304b9b5f014975a1eb3428a1d6968adb90166c259eda829ad014967aae9a12972575106c4a2bc3b38ae97463799c5726c1c9b2d05274531bcd82b3db90f453bb574b83910066fd0e3721a8166c1494406425699c7a4aae5a0aece4b461ba6d7216c0f140df5584f667572f0aeb9610c807dad99cbc57910946b231d84b575c8187fc9b0464e290ddc8ee23577b831f)))
(br 97
(br 139
(k 8 12 0xb43581c1f2e158dc9997d12f1229a1e95da82d15a1b182b19f444d15da8462b6304bd5470099cbd0c674f8cf6a3551c661f2f0907287d10aed42b9f17c1e282620c873b8a10d073bbe0f8e53210e5d8a563507c7299314af44bc19849322b839f0ac00958026a86c6f218a665b5a848462b0ae34391e83e444bdb8099d0c111c84608ed81e1f08ce4be5c3be48ee3d9911e294a7bb583b9)
(k 7 14 0x1225b9e423c8ab898311e8ecde021eadcef22232dd44795b8296e00fb5b91378c68ef214cee9991379225b33a3ab8986ab95b95c0c84b70296e059101fa5b8091cce0686027465b15cf20b2215d6e9602978790501b3819570d5e44d1cdf5b897d500adfbf36b900ade03571f09))
(k 6 10 0x5c85a83dc988b91126ad94a4d0096c00dc83c29720020e2315f2e3d1c9ddc9887b11dcadc18b93c838b92b02a778f798303907b94d55))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch741 : ClosedState 0 238 (0x400000040004100000010000000000000000000, 0x10010591119410010000000000000000000000) :=
(br 103
(br 152
(k 7 13 0x1184c3a994422616cbc1a478a46864c255a35520c5dd1a118b627323f19309ff4545d838ca097554e5e4786558063f17d4875031907f622f610504c80d6c4c64443590cfc0a690944122c96b44b71230374a2534825d5539784a12ce84a688d80e059c40a0948380e1086fd5526f06c1f6378061ad23080c0d8d1460e6b3f4b1301)
(br 156
(k 8 14 0x131f80a0626c7f221914f22350cbc832560c6a43f610620ff5c8fe445b197f178387f3c95657221fd4854bf9ff586321a1f80f4e538c8d203d2c840f430af199d116b90fce3833361888517a20efe1069c5383989786a038420720d38cbc8bf2f843ab3f7f0fe23b36afdc075f1900710d59fc395809ae011ff62580fb07f7197303169010a71780989cc1c2634834208080fb732d8388623869163b90cac434b5b131911)
(br 164
(k 7 11 0x118fc10994ffa44d18119ff40ab65e060c823a97f32516019197826a91797c050144c65e423138fcac34a709c1b1304c8dfc0300c8cbc4c86c9c1b1089bc84e2587e1096c6d044cac044b008bc035887c65cc3b83206ea00c644301270b75201468035b191311)
(br 160
(k 7 13 0x1785e1b861a80c8d2b464c22f07892b54e09cd21e0301fd29c0a74520efe2e8365d02fb30eaa1c1d9c5d03d697cac690a6ad0713c09c4bef210c9cba01918df58eaa9c1cbc04750bec3a83e4e07d109c6503d919064b6012f11)
(k 7 11 0x1fd48910cbc85ba51f958921f17d52195b7f112b65e0e3f9e40fdbe473454bf9e414a53ba362469c30d354fead0fea5f704c0a4b0f9860faa02b0cfc65cc231041c3cae88c0e1181e64071fcf227a34a1e5a42623157aa05faf2977f398bc1d4c2301f62f078d15656731a4430fda04520286c4dfc118d814ba4335d4ed5072f3f01)))))
(br 121
(br 156
(k 6 10 0x39898d51c1f0d56c94132104435189685635188f82b593f844a72f5b0c442470869c3454dfb9828470fb9805110d19)
(br 164
(k 7 11 0x16a487c144b03414051c81a38921f1656c94548683f7e1243e5a4a03e76052b072220d23235cd1c0d39908983e7300c113b16caa728e0625a73551cd64142315929395273026e6138681b099c89552934a129522f130e73e2f27771ccb22f11c22b59f034394939d4818311fe8130d888115b03c76175)
(k 8 12 0x1ba8d41f08c6a92591244a0f8627c0c5b6a01c25359707c1a331205e8d4716c3e324e2388b031446d24191f751109416b88059f014b7655fe04723751108e560361c614feaa980fd128468e3fd0073e8d07c925b4e0b2e01484058b02d0561a487c1325814068e25233904c25156181f7511234c2056ceb60d03051957026251509496129a84a0e0512d1b490b47dd70c0d0b64a0f122b8b6d40d0648ee6069641f2f39a98470d24d2879731e4341f17838b61f598d092311e957dc378f5244931a72d059b)))
(br 109
(br 156
(k 7 10 0x1386a8e1382d138b0024e132b1aaa70135250b415936f2261492c6aa9f1c0c1c048401c6af22f09c2656023554e021a1119007011909c3559032020e152f25c629ac04840062f14cc013100e1501352d04c0701abb8b9a1287f0c3d0f4d64e1eb144c3d4b012b3f)
(br 164
(br 138
(k 7 11 0x1a04c54310c81bf84e19c04130d1508d161b5927ca716c1b9fd5010c81e880de6aa516b2068a862230c8197826430d88c6709908c404e03034e660675a49238c68411a48c55b9a2fb2d07b165cb848d0a338a46c4923a143e0db384a6729c64040c009089ab85d10c0d9c03ad19c030d8087cf4cd2fc322101132b)
(k 7 10 0xc1b1c856764095a564a16c940339045922b3b1927084360d8841f19037500c47109684212c08222d29e300536390c9e81a46a94060211c42025b4e15c56025396d6832d5004b74e5e46124b41b1845b1602750061e4e536de01984f40484469843b03011913))
(br 152
(k 7 12 0x9603010704ba701230396f01130a7010029603392347036021526c2a6a6c8e4159b4b919281b1188ba813151d44403003a739129181c03130119052130640c29338d8810d864469610b351a1b1489dd8081bbd08c36132ec7aaec844c211b012141b25c307c8132d0cb0cad0844c1b12c859c0765bc06d9c941913153f)
(k 8 14 0x6117c48231aa39d44a3fd0621b2e8d51c2e9586c6a4a0d8d5d400c041c871c110f810ec9e808033f7e0d80c1b270382f0123390b4adc30d439358d436ce30d681ae191f54bc04fcc301c07120389c3891818fc5e0200c7c446453a3f4a717d80232078543f1eac8320e1184c09838d4131b0d4f4fc05fc0380854150fc069cbcad1e84d0e364541fc30260e0992cf4971b013f2b08d86b50fc6ad915052363d038d40daee5c8c04b40c838d40113799b))))
(br 133
(br 97
(k 7 12 0x1187c1088d4c4724d284235119682846211304223531e694bb3f08c425aba1740a3d0f41dfca57304c0af233ab42382d396c886a47085247b1786552ba1f0dc728929ed45f1ee1c8dc81329e46d4131508c442d2982603211184948cd80633320aae1f832060292226099f93e42f1743eaaa930c0fd2ae9e445d4887c66643f01fa050f8180a13a523c5)
(k 8 12 0x1696c1405210b44eaace294b442014b5651c43ac91217dfe6c1cae26e9cb6441780b020c80b4ee22b8ae05c529591f07a4a295e4338f6a522fe0e1f80f03aad2b982521e18547ba1c1b118c69d5414b427ed4ad890708635c32d1164a2962ca51b5511b9244912445f21b1031ab3e5f730464a29e9554c2238a0b554a5014b66c16828c22a8708c44e42da70361304f645473c53f5749))
(br 97
(br 139
(k 7 12 0x2e9e42b088b4a4728e1c8c8860f358e4fc2d08c15bccb8578e39e19d85511a39c8724cd382856231652273214bb33767e1c872c912e66ec05372640a397919c51dcd60d4043539e19d82ca38b24307ee38915fdd38280faa80e860a429d8c82b39aa89d0f510f4861f0f52c044b193fb7)
(k 7 13 0x3f2945a528b4728e1ca94ee321690976393f07c832471094a0a04c14fe5c16cd864723f174722112c067f2f7204c06322580c26420ca5c155c1aa380a3252aacf6191c4be130121790144da9c151cab1694ef6169e43d07012100e423c896795d2441c14646b0b2960a30c32a791073fb7))
(k 6 9 0x12c94625b30d0c31529cc02aa10c0739aa828ec03c88d4bf2b251ccfedc0050cfca32a96c2be340256862325b9))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch759 : ClosedState 0 238 (0x400000040004000000010000000000000000000, 0x10010591119510010000000000000000000000) :=
(br 96
(br 152
(br 121
(br 138
(k 8 13 0x14c708184cbd6484a1301e88090a1f03c4c24f5094567aa981b3abde1050031a030067264a74a6968f77d20decf764a83e3533dd8fe405098260567f512c3ec307c24a72ec42fe23ea80dc83e45cc0aed2a09fa821b97a882250ff0aec0f5ccae88ee04c421e5f9014ae74850280f1335355cc09fa9761eb921bdc509570e681b0c254299d0f6a128a246358983f95da580fd2391642060203c11a98731fcc0a5a3849ea10a2c1f23e101e8e45b3dd82cb80a128052c23ea865cc093b807771604dbd8a152ec147f39976b9d5012179)
(br 78
(k 6 8 0x25230990a25098a883a7c314ba233c68b667033082883751c896b154828137504d4e0a3e1211872265881a67a925812671f0510277207a675b2797511)
(k 8 15 0x217111607f83f64599fd414eaa6119d40290b883e421025d43d0f8841764048142111d71d44a1182c3802110848e0baa35484d511c3f0eea6292812ad987541b11c382ed81b20c3e46ea07c6c1f230508c8200ad90d3cb80a08f95b338c4943d37908260547cd1ae7f47090a64225a3808094b0128e3d75c319a012533402420988c1186c2414090147d50468e61ad5d69e6c7519c14e6015d62c3565c4c8421014968e1a44aa65c83e412a9ae7640902cb8f84987c32339)))
(br 109
(k 7 12 0x9213a80fd3849476a0987f0c09e29281204949c6a113219702a26a3078f41313cf4841e907776a4184bacd815230a203148387a465089908834884ba9c846098211e929182f1f75c501c262a1181c6113c304c39830038317ba81383391f09190942609bc9461e88c279b8a1283619131507c24253d52e2786128b6a3672ec3e1b292ecf4a31032e664913013f)
(k 8 13 0x12226030900601a3848c826420b44c0f66d2e394711d6232120a04ad44cb382819cc848844c050844c212918a96053d9101e11972d587361e8446402c888ce60c610b30e613da44a4155a81419116705aaa260a60a4da644d5411264a60aece1929e80a11a9c23390c88ad45509e1c1a48922507cbc250f94f2252244e4221c8282205048fb3809488280cb9253d3175)))
(br 121
(k 8 14 0x390c83610b88d5fc560d81ce2397918e191cba88807d1168ac191c88832390e4441f2138420ef22fd06b1203a0f0c3cc18b424169a8e4169a886c4041c9381c4aa4a0dd446fc830210df49c8187e0e038fc0f97f16824ba8d8c442236a1184e83bb0fc08ce4360607d12150e5b6a1c89c2880c03d121070acd439230110627019c8d42d018d8486b1203e324e18864032107119705b39471286c0886c9c0d886856a108e421c71103751a83916c084a211c8191811c29683b8579078b625f3402b585033fc5)
(br 109
(k 7 12 0x7901e283e12b53142d41da83f403f714fc6d9b63fcdc50fc1ff383f4042d41da928060ff6a06be0485b8ab5e3314f48473ad71c08c079c83b59b08c4e1d83cb84e23039c8ff0c012367e21011645a16949c78c06a0e027ece2c804562d3d0464a5abac1df81747ab20d03b3d09c600f14f5fce76a8acfe1fd9a6a9cf38137f43060031f66f3a7812c5d52f19)
(br 97
(k 7 11 0xc54b8e45d08a1c5a0461c5dcb969486291119ca3872322e9f8421f8e43907c842f3ce1f886d45d024e4853f17c865da4358e57c7a830f44e5d41824191c88f38912ea0f0c0f091065621119703c3907e89322179027c7991088e289129056967a53b38462b83b575)
(k 7 12 0x55154e45907ab21ac1e1864ec7e01f0d6a518080716cf4c44494065e60c418d47a4b83d0c4862afac86a5a5281fa7b83c30a77f0741da83d2b0f62c5286d9c1b0c9eaa86283ccc36be29590971c81af96c7a423b8b607062204ad4a90247d649144ad41cb52d19caa2112ebe672d92803671f113175)))))
(br 152
(br 103
(k 8 12 0x2b43e13b600faaaddb910133636e5c0908f44dfd9394dfb8ca025fd9d5a7e5a338245b0de293909d52f026aa2981f2c5230cd2f09029860512c3e13b72e119bc2a0561cd902130240a967e08cea0a68849ca789e12c24bc0716c12973612cbcfc67049ae6ff6f83dea84979c8099a050e55a430900443090121539569be41cc31fc2404ea978120490b376ec438d9cdbcd0919a69097b1f19)
(br 133
(k 7 12 0x613274d14cb8919de993baa8961c41f23f921c080504d7a06f4091689e2dd107fbb227978555b20c553d8f8495b23b72e0247d060a425552272099543e27c1805672d19d5b2215aaa8e130ff21b1f07c5b0691099b01a26491b2510986c247cad913f012c38306e23ac43c247c152470c9100d9c144187f562a92c40f830bc0c7c2434056194a031f9bfc91db4919)
(k 7 9 0x4da782a320980c4709392a40f89aa76c588c848289602803360095246728e19cb48401619528e7e214240f338283f852c425540482c18ce3484c23879f83d0f348b23d6705091f1965)))
(k 8 12 0x5a80bb607c14052f191f96a2a41443b6244146a82978c8155a9083e790382cd85eb53f690d0841f19014588ff4228e3f00a1a0280a7a3e325e029528e211fda801070844c4b038b40c8499c7c1442aa84b852d00f2e04878f9fcdb29b6028ee2d270041f1c138147c0e3204c16cbb1c1c7fa04d2c0e320ba0503cb8ba07c71fe89607194f1ec0719009f9780f3f07c14010706e5782bc83f912d99c1da43f2241c00b396c1291054b9b1d)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch772 : ClosedState 0 238 (0x400002040005000000400000000000000000000, 0x10010491118410010010000000000000000000) :=
(br 160
(br 103
(k 7 11 0x569260cd112c9f20db1441b79dcdde448d6836160e3b85aa21e1284a0f772895a46ae1fb10c0593a44c20e03b597ae33738d5c2701e2c0902792b83c0596d5a3d99c3939760f0d85bdb0be41b2a0605a044ac4a040cee510793)
(k 8 15 0x126968308c962898a3d4b9104a03418be41a5f2d81b2241bda48db5ac885a0785a28425f2d87a072bc884a837b49eba715b2207858c248984b62f90876cf68349b10363d91418363d250a49216a28924a0fd034926600c6c56a48395d440d2fc2c4a2da4817cc1906220be6b481159b2aec53d914b310a22e0f5070e25da8cc2d03d6c892648954f56c2db3906960f0b16b220bc691ece4392c0e661a20cdc3bc1e28665b0f12cf45117a561e330716c07551b4927))
(br 152
(br 172
(k 6 10 0x2d984e64896c3982e859cd56137026555b489ccd561430aab61546d25220b39bd92248d09cc3419d0cf616144062509a1906451284ded6c6d0d2f)
(k 8 12 0x26c0d6d10f64d91b8351f206f1803af40806da40de8b69133a98996d0bef4ab53370752255b386826338549133d8874dc670ea18051500a4b01d5b3874355f24fb16cc9245a33604d6c929153184ce91bd370a2131d2287aaf25308775b3982d9c03fdaa55b119c8a180efaa3e41d1852417c6c52bc8137074aa3df507de83a0b0f5243d91537b17f8169102ff309b84af6924899c33870da1))
(br 128
(k 8 12 0x1dd0c0ccbcde0fd529ec9c3b11a0e7927171ec073c938ed24a501c289881a18eed10a20eda205df148719ab4b6f24f22529071e0e83a1eb103bd801e2806f30e01d8aa41d07430f277072fc8fcd6ab8ec404ef5b4133dbcc393867a5478c4ec2c4d9437bae1b44c06660280ea44d858ec07b6818381e3b01f1f36264de220f2ecacc76481e2a582148ebaa4030384e1e66ee1981fe6f1dcd23289fde3c01814ac4291ab006136d0af3413332f790d)
(br 168
(k 7 12 0x2d674939813a5048b56c398bfd1e161d01c79038b4143c82826053d530255b419e8650e95884143dec0e839060f099e9d8736707365ab5b17eabad53c88962d039222f93dda8164181cf2b65e01307f8f524e60b65095228331044730f039b21b3bc18ec79b8130eca96c073301e0c27eb1414830981e3d4b12c16d40503fe33832f0d)
(k 8 11 0x273583c73548281e05ed0929105df9ccdc051b80a07ab46e5cbc232a88620d242e4e04f25b224bb9bd882937018860d07a04147b52549542e0b81f6ad5485834bc034384fa21b81a0609a049c079b80c0f27d17709c060f49c1a56976b8a0ec1a430303c0f13c3de86e1b83e44300c266e2493807520689e1e3e5403868d23299c260686075060e7616c66bb0702d0c510990e16364e408ca833b20dbc07ea0c4cdc0dc0fd93988b8034300cdc4e20cdc8626b64180c26038131b87270b20c4e130d2f796d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch779 : ClosedState 0 238 (0x400000040005000000400000000000000000000, 0x10012491118410010010000000000000000000) :=
(br 139
(br 160
(br 91
(k 6 12 0x47ad4b616caa7a12cf43639230e4ec1c216db1e331ecc4771902c6c1e0c1d8b8f4b519838720f03cf56c940acec31070b85)
(k 8 13 0xc42b4c40fb431987ab722096363b92cf4ac0656bc83dc52b65cb40339102126b38da43c2c434897ee336d1f0e1608c94230fe9223111c398a5ab616e938716ad99827e8384341bb8e40e1fd0b60bdb02c46312f870bcb6b44180ce42f47c38060f2502c020e2e3a266ec91111e837bb20c441e5a9ea5823330f742db0ccbc9111daeb8625ac89ce13f5cf1e321fd3903c25e057a1e35a0db64c43048898a6d3d154f623398707b8a07cb91e23392d23522330cc02cfb1ec321d00a443fa55070d))
(br 128
(br 97
(k 8 11 0x1b6ab6d0da5e36d593ec48f8a9c2961cac33ce0cf5c7b0fe9027b87db3543291ab9d01cee198c9027764a64c4871dc0e67220380f9a3b9e8ee1e563780c0e418ce1db6843b838ee390fe9222bab0ce1c0c87f42bab2f61f14419d80c338700c1db63c190666419c3b687bd51df34ac1304e64a76a9884fd190f7aa565e6a8b63291ab0ffaef4095640c38179927ef58ab991581fde9f78f79)
(k 7 12 0x5603007943d99e399c1ec39dc009ee1f551e12cac0615310acee363d8f7aa3b8d80262369e63d942c5681f6863300d6e445fb35c6160c4bd6c47858b722259887fc5b18d6847bb958c45c038556ccc745b418b63d34942ca1e40ca23c946dc1f1c00ce59431251b4f2b707e50959c074b49))
(br 176
(k 7 9 0x6eda3c654384943edce88a878f9507622688277a2a030ee74e4124f494490cc347606da9ca0b39474330d2f07b710c2299c756c65170c413408d858860c83843099c81ccc34432480e3b3fc81616c4c078349c7006b658a1c2d1403058b66b15f1a8756144e61c0b070d8f79)
(br 184
(k 8 11 0x89321e1f97683b5ffbb451eb2ad4ce43915839530e41f32116b40e568295cb978254ac14bb0705a77004bf256190f97091bb5683922730f1edadb8622302c5a56118b514996481ead2b12c8c74c90ee723d9903c2d3d2b0e48c340d054c40d0a9187a3b9cc88ab77258bff3973244165b0f43492576a418441e3c85599119c87f473195243d08ce436ac4515496936203c2d223381f6330b86c381e119c81a493d2d8fc5)
(k 7 14 0x48a287a1aee244628f450f51e1a5a18f7606568f4ad2c4b8295ad6071762a073714cf42bedb707a2ff0d63d31159783a95168347716da80597bb8e45fe1d90665339147f9069c8329ca2d88450b488aa230d87074674902d140f0d2d8fc50371c85883c749bf3980b4506e2866c72fd9cd562f29940d85a282b970ef322bc50d2f79d1)))))
(br 115
(br 141
(k 8 13 0x20d2a1ca541f207299d10a83e477258f6912d27dda82b018542c1a5e03a5a1d9580c2ada068ec1516216492dbf0dc760da5d18f0a5870d099dbb50f4bd1e5a0292b2e4a9d95839471d8ace883391e8148e0f4b4390b3b1b80a3d0d9b12273431b8e649470390b39a18e649471b8359c8f61c36944ca5c4739a103499479d690d6611bc892ab83b2d3b8760d3909616491b407c8128599c50e4366b972d0f4721b021df14363d02c495a834c43a72063b86c7a563b92d5e258c25fbd992c4e4912557b9)
(br 135
(k 7 11 0xa30a8f49b16ac42c570f41ec8aba983d911de5b87588587bd8922c55d1e162c43c2a790125bab57734712447048847ae639ad84236c7936e616762d812ad8e763361e5b9b40c058dab71e2d97bc9224882ec4b6ae6e1994633912d466f66d8bc773cd5ad8720e8571415933cc785b488875c9107d82a7b33870d)
(k 7 10 0x341b9705e9d792464c0d8583523728612c73369312c7372078e672370dbcad81a258e56ee62583ff236a034ac3651ab47b222c6f5c6e6ae07a0183ed0e44b1548ec2191ea93b2bbd0ed2c3d9791e8ef2160ed220fb19816199dde8958719d49223b4b00cb691790d05)))
(br 103
(br 145
(k 7 12 0x4c019c9020a1cce46e271eb74e80d0701cd626da02495133903cdc3616cdc1a0e1b9ec3c8484e3c47069782cd81e430e61213790466f4323a58e69111c4d9c119bc3f63452e2ff81025e62c55b9db66697ce826f21aae0483c8b0da44de8604a392254c786c980612ab95e019c81703572443c2400b8e04511b656746193184bf91b707b9)
(k 8 12 0x33834573cc588f0d0d97a798b9326c5e16ce6ce628036d790d8f0e6ce0d571324c3715d0e2dca4786838379b06f36578b0871e9b2bf2936570d2300f97b705e1b361450e4c049450c1aae0ecffe518361625edc97bf31db06d6e194323c36e403f163c1884cd83ff0568631095711c6f4393050f38a0386e6c4393034a347064e686ae2611c1b36308342f266751d5c1b628ada512ab88e0d39b9234b))
(br 121
(br 135
(k 7 13 0xee0615084e76e1ca1c5a0d1787287168363c7317db80d332fc01b3a2c1b8a738f79d104b73791cc232f0760f07d99c230d076f2971f8b3a00e549d390940f6e2d82c1a2d8d6431d85843030d8f796d009e501e72ce2e0a83c0e1603ec051e4dd9c474b7312c95390386cd8aa0b11dcc7311c2c6149e50640b212c472e6ce11dcc470b4b04672290a5ac73790d57)
(k 8 13 0x12d1c5f858e7060060fc50b1edcd9c3986ce4f205a5a3932790d07b253c8b815c3a3af4f203d1d2c2c03caef4ab7911d1a010cd9d2c18a3e1c67521b260a2d8561501858032585a3803b5010c2e70672a4806830d05b06050925a25859d822833712d1c830d9b20c8502a4a2c0b418160286214c3166e02f940b4b470961ff0d572311e335b0f7360bfd5c04385ec9417c82b4592bd808b8035b0a2f706e67089603010b16c9b2b9b893c715e2c2beaf284a7af6920af0e5aad8192447d481fa03f56c517b830d07))
(k 6 8 0x91054302b220e0573d4b2a416442449488036724946b591a726cda79092919d085e55fbc911513)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch794 : ClosedState 0 238 (0x400000040004000100400000000000000000000, 0x10010491119410010010000000000000000000) :=
(br 152
(br 158
(k 6 10 0x160a09009190d08c0b13476505423050968e0d091d034058744c469e08c2d1d142594406134703ace0b4186d1fc83c4c7bad47c8c27b02d1c1a4fe33a407ce881a91a1bd75)
(k 8 11 0xdfe32877c4ad2f8bec1d61084c5050840a8a1153fa25e28e8dabd155038aea0840aca0291d14c50291425e29ec24740b41ab5d65f6c048282c551091c6d8f85b28421bfc9edb0b450131484aa81e1f0b246b474db0753d522c5521e3d0f859b75aeb3602c120a19e7426628141314852219d094b1d03c09b7e18522a578a424a10847a0f9d0f9e4611fcf64709e305650f2a11502ff9b5e9362fcbac65bd79092a7142899c3a131538c1459bc8483b8aaf97519))
(br 144
(br 103
(br 64
(k 6 10 0x8bda11568d64302a0cf232a0c050b1fdab6fc07a28240a1100f2a05899b00a35849153c0ffab6acf76139)
(k 8 12 0xcdb10df0cf63d956fc1ad3fa1bbd19a6fb232156fcbf0922cb88a408fe55e1ac5406298f72f021202f560ce42201412151fd832223955f26681fbb60253c3ff81fa83048cefa7f4bf61d7b4da2a8eaf66e6b8aa2fb789aaf102cdfedf2fdcb9228d0486ff0b9b102ce6f859bf06259d41acab7197912c8a6f89645db9701c0b038243c44b265c14db379b012df558680b3d848142ace6faad14e40be59bce07fc922fd8dfe27eea893562282297b62181a0e2313c860d09df199d))
(br 133
(br 172
(k 5 7 0x17db4ad3700565379b016831140aca6e22a25b4642717cc4056597)
(k 8 12 0x328bf6f4379bec80fd36dbf06da204a40340c583e5c052e83e6c673297d0672149bc02849bfcbe1bc1540b5a7f44502f780a6b195066fb20289d632e4188345048f8d98304829cabe49f6014d6ed0fec6f7ad91b26d83bf08aba229b8f5078bf4166c418a883d90520c248ab5398f1d2d936df81683328651fdde883329bec8ce656d190526b0793906ad2f988d60702b2cb85df4de827912ee0c3fa20fa0db4369390662659701522328f92e029bcdcaf3b8ee096b2783d939a1))
(br 115
(k 7 10 0x3641ae8315d0251ca44736c3735a0efd36163280b6b27193b1520d1925d3605a46fc11c18c83ec0fb5c2d1c14c301fa0936e0c0d32d08b21520c8c1520c3c2674645f28464830aa048cb54ea3fa409418d683a120e3dbc2c11824651a07c1f6d70b4739)
(k 7 11 0x2a828763202c8e72058140505cb8092930c12113b3252e0a3220f0c832fa38a15f418c90616724e1a2a9078609c06090d0a1670983027091f0260cecbf1c834aa12ccf3aa13c8f828c8f68d0c99ca519a0b1a048146434a527a340526cf22232968e338390d850446b0901cf23b051f0b65))))
(k 8 10 0x97052549c650e8380b10a28c707f9bc776c02938421e8284e768a01c3d051f41b283e1a8152c111be41c746409d16fc65138c84ebf01c64745487c4c1d8f938ca1d07db6d014ba016120a2e8f20a07691d06ec5078982a1107096079d12c5fe79056509e371222635db9d0dc6a052443e7a2ff0126e3502bca2cd84b271941c098140ecb364880b0d27016ee48a5a28aa0b65dbb5)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch803 : ClosedState 0 238 (0x400000140004000001400000000000000000000, 0x10010491119410110010000000000000000000) :=
(br 103
(br 160
(k 7 10 0xad0c12750deaed2026041e2bceeb6092b2704a511701ff81288484205f55be560b82e92a273b7edc0428b6893760ce54924a9087f495109263495109263e241c07f143395752541c2145324421cbd848d21883809aa176a44a15866da21077f0cf7c391741f2c58f1703)
(br 64
(k 6 10 0x1cd201c3e24690549c0a079d05144b68ad997aae2b85c032cc540e574f0921727ea187fb100a1744ead489fa1e0f91a4062185c120e0380eda4fd203c141085c3c0cab27c5)
(k 8 11 0x3fb7d0c4e0ff166864893b79aa4bbf8bd368392ebd0559a18450ab6a5c030aa07149c9700cc5153aa780e152299cea4e17b160e598791627029598a2a869fd2fd8ae0335d7e05c0c152bb481dfc032b854c707d54f2ccc70a4a2da0e570df8e37945b58a2a8605f20ff015ce1a8176dbc5e1082e48884041fe34815bdfc5144882f60113cfe5fbd50f07c8028ded2ae154f02b6612cac1c379582a19664882879220a9ac0e772b279d)))
(br 121
(k 7 11 0x4e3b0041fe01c0b3a03f6851faa59b780e270b0054c8c8c4978b08f3b831380206db6600d245fbdc1852020e5988b4f078397e3d07828064e4a2e095252a01f126a69256cc0a762c80a1e074f002561280fda149271f)
(br 109
(k 7 11 0xbb2b8585fd1a40f632201cd22e038ae2616f6038cf901c5407311720c83130b11a292fe80e623e760981315188b8d207d99620f228615da448c483e120fa4404510524951311707b91720200fb1fe340464013117e110fe998b851009882632098d91a008243fa563e0442a1897e36021fd0b172528d0ad02070fe8d207490865683139127)
(k 8 12 0x1d0cb72203fb421298e0f1e03fa0f722e1d82e01070eee60c18dd86acf90555cb154c782a599da484ab30efbc39014946d0ec8633662a59814c412c7938b966ef014c4210be41eaba787a69598150c4a9e9a6e6c4051282e5b1327910140169588d37258a7805ef014c4ec1885eec9c7d1447d88954b311420ff38c77aa58b7ae524218ec54032881d664e199520a24ae544c45c24b16c4620ae8b622898a1828a2d88894b17544c6e4514084c924f222e6c46db96e4c407f604a219271f75))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch809 : ClosedState 0 238 (0x400000140004000000400000000000000000000, 0x10010491119410111010000000000000000000) :=
(br 68
(br 103
(br 160
(k 6 8 0x75348120b1790277c501e6b01b7270044ac4859dc17bc848310b226446d2471d92036e0e0bde46d4adb87b75c503)
(br 172
(k 7 12 0x1661a818160a05816771d6cc06057b005fc3c3a82644028e096120259bc45e168601c0a45618264474a3f4b7f117858866904cd21b0fe812035bdd9235a024e7886f35cd0cd7c0dacd141b1ababda4402cd88a09b38f4f)
(k 7 12 0x9e02a189c639b407f54f1b5921e63a18456d2471c9c5fe27966050bc1d0cef2ecd78e20454456b6d2727d81589a58864887a3c14478781806090264447bd8581b410127c50d205110d4542f030051c9106c6903816451fa20c6a057bf10356f0b48ed8665e1e5981d223456fe22f01432cc1e598a82a450086612598b8189b36c48138e0e9e0f9)))
(br 99
(k 8 14 0xf6065cd2886c5b1779027900579eb4f0dfe9b6ddc8c5054331014b270818d23c82837bcf581a78d2b3028af5b842f2c5b11e4c4b3e10343162d20c5d40ee45981824c500d880ab3e10124301ef0f4501c0702c355a83e5a42904c0e6907cbf8786b04d99a51c18b4dc807078ee0979b343411ec0481a28860482c3fa04a64ef7659d6a088603491767f925993723581f1c1e81a28d20a71c1d26dc0b0c424750ed68d0ae60504b509db1dce40495a19020903c527)
(br 95
(k 7 9 0x28028a75114ea2288265c5db3b00385865076ee475004066a05616010cb282a380a691a824ea654f0c46a03a0db40b00958491905682038a19426163456647410105c6649197927)
(br 101
(k 7 13 0x2c5bdc8c9520b75002858c9c227335f0659c29492098142c544e32217b0d2059b0da2a05bcd9c7952628a048b34f09c0a171e0041f619e3819b6d9a2833b302c5bd88f0b01fd558180a163209c863221016765013b704e946232a901366690241fe46456315cdb9384e0909c27f7b7130141)
(k 7 12 0xb3098024edb1669e011940e3232d4818b303b281d8cd9a0841188093db805049ec64620292cd40559c784b312c63dd407f492323100fb0ed27163c9c195d8b30f7b062d37201c4c1918c19d807c9a86ad2b34701c00b1cacf4d66d078320aa0fc4130087f55b8a1abc40d8084c3faad7927410b)))))
(br 60
(br 156
(k 6 10 0x820ca28509e4d432ca23a08f874973c8574a190d28400908688201c064e4fb18e9727a191b5)
(br 172
(k 7 11 0x5889c1952b2835474109e473511c9e322e5481b0127ea89f4a3a0e80180ea958ee2d8185d6729c7c8e5b09190d09cca5284eee8d13c0d140ba78e843270e89e4313a2c8805a77782605150924748d3b49144511cce064c82b2922a91d10c564f1dc068d0ceb605091916c860591270d8f)
(k 7 13 0x28b10834270d2279de90d2274107f91e44509a8642cd29dca703385de12270d432a56511c4e823e13e942ff1d00a5d15a8694321a5e0f81243911a82e9101bde15752441a8215856963a261947c3295865221a0ac2474140d01bc2154500a1aca13e3c740ca50d8d4034f004cc92c17778f0d191dc770f408120ebb958b60d039127c5)))
(br 52
(br 72
(k 8 11 0xd43349edc6504046223d0e8a0ca3d947b005064e6ba3a0859dea7189d4a718b6c31474118a793b014793547651943b8d8ac6a820ad94198ca0db815a050404338a4e3e0c52c3e872084b0f82b28ba050987dd47b0cc62021987c649c1ac49ec35198c404075987c2e84f842a274119b7204f6026647b3117213272b09612b7019a809162b5f01ff4702741d53304e82024074e13671f19790d)
(k 6 9 0x9d0420858ea4103fe81105ec9e476c2cc8fd0d01007412b104ca42310b08a3da0ed8822b47ec8db90e09e476c23462322e22c036d190d1ee3216228f6492791798f))
(br 44
(br 64
(k 7 10 0x1927842130b034050143f2160680a168fd05c4b0291434644502a7cd84ca2f5bb4236604e1605b28b8334f1d01e5d176684e8a1a5e02ab145139942c0c87f50e01596a44e1a2a76ca92f1dc5)
(br 80
(k 5 9 0x3d10a08093c5c210b004211a83e41a93dc86813a08584b4f0670e41010dc5)
(k 8 11 0x63b24cc5627834d41f19482161d0753c5fe0683a2e80434cc41068c83e40b0f9141a64b1c9c331db903a1f06d283a0d139983e6a1042c4f138f827331d17f81b07c1a66197501a821d130741a0a0f90331d751a97a0780f249ee7143513c64ef5889c474104e321aa951d947ca50544e6a193541dcd87627951f6511cf682162789e0253cce2ca513d1a66363a2387447c8bfa17c8c8131d198ca33161941c6505002ba1f272b1a469ef17f4450280c54ca09866cd7b27350d79)))
(k 7 10 0x2c33670cc62b605879351f6506a3e2386a31270b410ac662189cc4742280a4b651be024e3289de4d4a7334bbbe4096d67e2660061cc43429d04049e37c27f16da08580f01a2c8883db4893c025293d1a01f10db5)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch825 : ClosedState 0 238 (0x400000040004000000400000000000000000000, 0x10010591119410110010000000000000000000) :=
(br 84
(br 78
(k 7 13 0x2d060b83ee33381724dca860ce44199c5c83338f9d8deb92481f63fef85a085d29174ec2933972160edbc1724dcc19c82e07d82a28ce0f85c379da4c197edf08cafce07814ae3fb0b750ec752fc145c050b076149e5160a6e6f1f650b6173b138ca67d51860115028247b17054290f8907f86e430780a060e4ec86378310d5dbc5b819120e5fa3c37df83b91d)
(br 158
(k 8 10 0x5c85906118122715c3b83236f09c4772168a1062f174892902253d804834c8043e46168205c3e91810622e188fa44a412c88c4461648881053107cd9052383751bc520bfd3a8f6700f9bf05ffaa7b8bfe0ec7f7ab1f0601817ddf8cd27eea809bf8f83b923c23b906c2908e06e65c7b0253c860f92f0137200dbcdfb90b3551e018577d9c66eaa3e0c21c5809d50279c4ffefdc902ea5e9fd1d)
(k 8 13 0x16ed01436111fd80a41c4916222fd032829d54c7f6ae194942f1fd04ca166aa246557c84f231897ba9aab92ad5f26697a24741147c940fb2828ca4583c0ff178463107dcc1ba81188a241fe22411231f2f0360d87a2dc858ae1b2e81e1208cbc14230d81c1f123bb72e10601271b115745d3b114ca4a0d824418a5ec4a015d03706463a07823450bb0d74096182a0f148b9bba875ed194dc5314a2c7532bccb8284583ec8368f03e5b3da32b681d32838ca750c4465e4888ee60e5e24910468a650f2d683410b11bf)))
(br 156
(k 6 8 0x16128164417248412298858254122c8df825029985d038580e4a228298803a08588a4a059197)
(br 68
(k 8 11 0xb015390b09024233920c464a01cc439230b411240a918ba62160e40c89028385645d40480c022e2d0048216ca01c2caa0246c2339128371cd080e139cdc85a082302a161272054502c0ba1006070b8f65124839138c8216ebb208824314508c07fc880662ea00c5c160096b280096918410b0b926944933075832085988824501dd646849109411f08364e039885a0811938c42d142318851039175b997)
(k 7 11 0x36c2c253ac881b0911881019380e039194858ca45051224e65250c44691368660598a473546eb2e02c1c0b0d02c1a01402164608c151b0b09451c2010b23b282348a38461b0b4101646310be4f920c8ba9c875910680a48bacd8ea3aaa834759139124c3238b8461a104948e759197ab))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch831 : ClosedState 0 238 (0x400000040005000000000010000000000000000, 0x10010491118410010410000000000000000000) :=
(br 97
(br 172
(br 92
(k 7 12 0x270bfe13fb87f40e0864ecf56038ca26219ac9c27c7074ca270f11c62a969d519c8ea311c13a301222ce1fd093468d070ca27471d5ef1a13b3d59be330ff44fd37c1fff7b1f301c2602a28262181425a43dec59d5231750961bb3a344c04a3416ce0a076515e52824546d430dc6aee5885a38660a8dcbcc41dd2886063583ddc43028482d9c2d9ac86da0d40a43f79d8d27d7)
(br 78
(k 8 12 0x837520c9c0e050762e49130928375038d64983d6d06352706a8e26ee3a8472d87306764e2a66414831560fb0ba39244e94258981c47050ca8e32ad93c682da0db44c5b139065b1337026b613c1c98135b41838758322884d43a8874526630503106058751827131a5c45d9dc9e0c6a4982a3827ebdce41a81926d249932d1392702c380ff97fc13b6a4c4409c98149fb56075b09)
(k 7 10 0x23828b61aa3898b6265aaca8e4e2d2f04c16098144f8a115a435036d01c67238280519b386d6534a38988631254268e4ec70e3a8ca264c8ac9c1941c0c6916d944c13450d65b19d0f067207276d01c0a355e2b6260e59c9f7c750b6ca260ad9c8a750508edfd2acbfe2c51f545b8727c59f)))
(br 164
(br 102
(k 4 6 0x26ca163e36a016a61d1418c3833f1b527)
(br 92
(k 6 10 0xd5116a4450184ddc030281e2602a29c813110143d75329583c069608b54ab0c63d670793e23c7d77704fb9f3188d338883e752c0aa0db53a52906ce0fd13927)
(k 8 12 0x16dde4f6a73b5447190e6d6c4650d40a8b52016c4620284d940b0142667a503f467192787007939caa7c402d4d3839271919419278727e80565228b679963aa8e08c6a8e67872708c063a828b616d951c4c11a3806624ec62290f4a3a84c17277711447439384883270e9140c64bc2321c4c4b3b8e4119a2de3b3911d2c098745ddc643c464468e3187271100a3193de863052d4324680c170e4f2a2280c9f3193bb8418f49c05659f5a82765634b2b)))
(br 160
(k 7 12 0x3a81c7447270ac220e49d8c229d6a4273909c1db67c1104e5e2b08b683a234c48e4ec70e2383a4b01ba81ba3d4a1c96019c91926b1022ee1ea582203390fe82293368e61c9c910e8b7064907190456d872d007168ad2e440628827c888ad2c923b81c9706ea3442306036502d393f0d65a2b23450dc7a0f0380fbd3901db4789ce887a561dc73227b10e3444392d27b5)
(br 168
(k 8 14 0x10e27320b3b849a3a8c6493870723d153221ed205b5090641c071140b5200a8f5207192c44502d49061307b51161c016a69c450e814650e4fdd100e320284d3e1dc4c0e32ca1dc64772451a9602d4da86202d4c3ba88805bd08e54960c838ea45872b0e50e4716c65471341813118560a07631d2297811073c40fffbd582208a25dc05349c8220ffa252c650e83f98161cce809472f1944447618264b02b3aa43502c6fb80e46899120abfae07506ea419183a830700fb147194d20fa303e344c0baae61d6440a1d07a6a05452d)
(k 6 9 0x9155bc4221395902350e41e079904c0a69138884e452bb515207992a42487a104eee220387a0f27234120a56320989c031384e1c450e40e2652a345b09272845e2b03196d)))))
(br 115
(br 92
(k 8 11 0xca1513b6c4b2ff886028792a3927d50da16e8f881faa6e0b6044608c4e72da0b604a9239d04eee4b9ff704c391e814ec02d52ca1d356c43cdc54ca92cee86409e76211f680b690288e641311e18ef128f363a86b2d89814ec01ba8d40a86388d26a258e4d5b11302c151c1caf85f750d3323b136d4f8050b41994266a978eabf366e628dc7240831395fd1354054c878b6733a0868e5bab0c4b60b396d2779)
(k 7 11 0xf2b73e43858b60b2f02c07462a464b154ad42c2580a23a96112c23a919490e4da1189efc2f15cd823a92a50e5e3b92d0e578a5f9ee87c509c6edaf33f0600bc63392c0a7a625fa8c5e0468627c508ee4439b871021b01e153d9b06cea27b9f10fff0f6a16492d))
(br 103
(br 92
(k 8 12 0x20c751fa187e0713f5881d52f7c4dcd5037712df1d1354d719eafc58c1c8490c090380e767f910c350e44d1c13634b0146a0f31bace87e233a883392709d623900a2711fb96e8896111d497aa0ef562d270e48fde74ab6a82623d763c506fae11c17ccab1460e0251d1a67abf3156c7ae5ff0df2d71dc13561968c3a9bb396f8867ab01d320fff9846996183fe5a0dc0ace21c694a0946a3ebfb89631518128e8dd59b)
(k 8 13 0x4688988f1a30b00703751122303038580e19426f209e281807fea41c07aa04c46250303d3ad978a32a427250ecc69b5c838b98827110262283036839b03ff720f4a09e1d520be55306070918d8a3280ee37206b601cbe6509d186e47138886f901c1a48c8f7835c8b94b51ac49d1b6e41cac37cd76d2e49fa5ff2fd7cb91d5b7560c17ffcc5f3284f568de418b4627ef98dbae5ff1aea90b1b58ab7aa5ec2086630e615f9b4431b8b64f8a0b6870f361c61d7e1f81c05f2b70eea236d0624e23c5b92d))
(br 91
(br 139
(k 7 12 0x16cf1b5b9065e45adcd88382d8cad6e41732e285b1919585e44458a399c03b687b7908e289607933544fdb9610aa96b12e41ed4019541d9940ce4d1315e4c51cdcbb87f4650474a7755b100c1c660c32a0ddc652a9c8aa9601cab06294078d7565797307565730cbcb8ab92d)
(k 8 13 0xc6935c9e4315396b620e0f40e4ab529c668c3c9b98a00d6c656b7204b736ac6221b83c9d98a58c2b5071eec60ce303ce3339b908f706e6418e736b92d03dd11583a0c393b81c443904ddc0ee6729690630958ea133088813390fc26eee603cfcb71411011617b3183c98e6610c82d815cc4c733f6704c63071fc58052983dec7604daada1904dccdc02b9b1babc9621107247064696cf62db18236a190a306c20e2db965))
(br 121
(br 79
(k 8 11 0x1c8194613814443d93c1cf8c59f0dfa09e7ec44413cfc1a8c628c503479f0f268bb54f8a06c65eb603faa918e1d460167cc287b1030b026629398a9b050b14ec609d73e36a875b2d0951c9b92c4c4ea7fdc1ce89b98c1436fb9f8ab770173e962042cb49f39271a26df70880a27f104c4e0503fe0b46ad8f707e616c4c6323828390b3a93ebbc80ff9e4143c8588dd75b139b73)
(k 7 12 0x1462f254683817271107727b93a92e0c4b10e4b725ab6428587292d1c4c4da5b961506e6399725a030ee2e0b0705c0a04ef296e603edca02ec6e45b4b034702c5892d1c86259e49dce140be53e0e2d25094f605f20e051549c5c431d89c6e6bb55e4079b738331))
(k 7 11 0x2e398b455276710c2892c0b620e21d180a67014964fd19c97e63392f1444a73396c88510be45c4b338a20ea39105cb4940be40a2e4399c0a5c8dd2e445c99ac4b94b5aa1c2c1b8ee6c6db92d09c4da59d8da9b377383))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch849 : ClosedState 0 238 (0x400000140004000000000010000000000000000, 0x10010491119410010410000000000000000000) :=
(br 84
(br 103
(k 8 11 0x14090a9fc181704dc89663bb89409bdc503173121dca281b91717312091d6dab917e9070e9750709706139224909f483ce824a56241ee45492e0f14ac024e44a6ad481889430249c9e0e0e56d5a3dea9aad74f08321b6ea8d56d4f1fdd982da287212128b818172ffb549e0f72028ca7e40894540bdc83c4e328253c0f14bc2101cac3481d1f203f0a98e18112e49aa7f01eea9f7a04e8c0ec904c0a2783b884a075301cd205bde902f4627e87737dc8f63fd47c807b9bd07c8ee4b04c9405bdc557)
(k 8 11 0x1427418b82c8fedfc4312ee4ac4327ab84e23222cf5c0ffd882615a92cc2559f095225598a8224e54894c45c14432ff6258ab8b30298805433f93ec564250782e4e23228a0b23381a0ecc13b3a0c1c2b98928bb28ca27037c81b29d22b277f2cc07655900665b30380e25271116408988864fb17501c224f222582b521d8163b146a456cc0a838af6609d8ba8289f8ae0b521bc0ca23bb300a065ca883b283b4b2042a11b300c6ad0a8972d52b07278349))
(br 164
(br 103
(k 7 11 0x1781a12255ab0d2b0aaab0d5700c4e220344f565f5a04a2fb832ac340513834128bec0dfc40938142702c18ea653d895120485f9c17ab032f03402879781307c8079202de8bec0dab574f)
(br 121
(k 6 9 0x5f60a1602c9c129ae87790b052f01a0b57b500af601436a4068289d54178289c2eb40d1b40c0286a0c0b9899c1a065e03414833f17a5eab03794f)
(br 115
(k 7 11 0xa92480a18818164e2e015642d9388c8849e704c9687588bec1723926ad521a4182fb5586da84e5c89e443f1e42a263c8280317270dad00a175912d7a2f2b827e979831622fb04e137725978eebd5704c0a0645f6ab27790d4f)
(k 8 13 0xb00c5c0b00d3e0c12c0ee4862040c9e4448aa6651a588582a1d9882e63b10302b4080c4b3b1927c18171911274906f4b3d092a91915c576a4f32532b5ef0a89891813780f573ccc826c90790cac144b19812b5a701e6719279576b6219c65022a09e87b91d8becc40c21c64dfe08e87a1195693f6c1e464794fb103b3bc190c12329610c12323c8ad561c5f6335ce9e5899c64bcad0235ab591124430f1259c15c682467033b8b8c891794fab270d))))
(br 172
(br 90
(k 7 11 0x554182825864d91ac3a50242ecd83066178b2f1d30d4a593360d240da2c33068a6681e3919114b31d05c8a05658b1a82645210d08b661d524ca3f8e838ca0285d156405c9d24170282474548313b0fcd9a2c1df859490065e3a45024960e8182e261962d220a025b49c459b4430e19450dab)
(br 86
(k 7 10 0x459115403028c869226504e32922aa4405190db304e5d0991434bc328741c455904f22237e28cb29248a29462f088e85d0189c542704cce1d0317174531313888068b0b232a92acc94a03910514cee3f15c1e0503450dab)
(k 8 12 0x5486926ac5082b0cb61d18805a92d91c368ad1eac0989c0a8f421a5e09c5c138bd08065b006ce16ca09c06622fe0c2c0f13c8a28034710616030f5c803833b11c1e3480ee476ca194031f9dc1a280580c5c1c220580c08dff48060bb38327491521fe82839472e8484f8609994b16911c9c5c5d10a289259d4888fe58a38070e2f28d0e2285c0a6243806fe9209db442e51c4156d0347b3a11469209c44031a44c1327170442e0a1aecc266913815151c0309814098b9381727455bab0d19)))
(k 6 10 0xb5328742c09e0c6427b5491063a2ce0d153c4902d5a20c6526ce841ffbe292189ee923200317753100d06ca41a280e3a9efe18813c8da936329209c8b221dad11))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch859 : ClosedState 0 238 (0x400000040004100000000010000000000000000, 0x10010591119410010410000000000000000000) :=
(br 164
(br 103
(k 6 13 0xae33460d04c85ba88c4b135702cca1703069784411bf0ffa1715e8c1d55c643fa90d16c9e5e00319135b11ab1aad72f356ac771c81e034b4f73)
(br 121
(k 8 14 0x21449750288e02a1c2c9677169383ff0bf492262500ace02868260517dd384e050b4e60b4e60b3ece0896475028198827dd6c40ca9731d4447299c14b526fc12cc44a07a48e66d0db38184a852305b6f3bb38442da5567442d90dbde439bb8782dcfa389499119cc2c0c9c16cbc0c0b2d968445b730b42273490952dcfa396a161a260681af2069784ca0745b25f91c332816cf680d4589de969a201a0765cc14e4253a84b1cb98b41405925cc54cca34ee0b0d139b)
(k 8 12 0x16218184425058aa7e2adf969cc0b02816e19d814409b9e42f1c0eeb33e232aa393e2339859c87317ad7c42dbb3f19c2e0ec0af356321a02c064fabd18559f1115b22557302e21518bc0c032aa44441380d9c6748a58060b0559154430b733136c399f1926d11a3978a9db0e67c6baa59d625ee60184c137700c16964d8fc330e2fb014262aaa5233213bb82fc71ca9c32063fab0d75)))
(br 172
(br 103
(k 7 10 0x16c160e05ec5521a111900583c585b071b9b05d5a78d48c979b20fe9e0e119bbf07509cda7835c2c1427365ee60a603070142e11133904d1a03bb8471703191529146838d48d053342e11139bab)
(k 8 15 0x16bb36e63397c02ac85df81680eace672bf0b413bf0b6aca516b9cd97e1d9c93a482104d1c1736a70ba03ab1900a8993e4136d39133565282dce6c3b80eac65d417e3864724e1a00f3f7e018060e398980e6893dc9c813815645e11670682e11bf006050dab1908925072242e1124822170d1311c4f1aa164f2d978b59c920c8680d5316d585b7e016de19be216c32f67248168d4773059b65))
(br 180
(k 7 11 0xbf0e42c1c3f0d17e5a10c54b1014ba2a1a2e814c5cc2d00e03a1310e436e4398a80a032ce0a0b898a86872733157750420384db44630c15cce45a85c34646f09c47a22c96a1703158b6fee42b1d40a5a038ac052dbf01ff4c965860ae736ca15ae4050bb0c3fd57044b3b0c1d3c4f57731d)
(k 8 12 0x294445a14abae311310fe0e5915292222496b2874590885a110449d241701cb22dd112445943b722382c1558e1805ef175222a09a44bb6223952b1038b574c45f189c65f56d892236dfea4545a92ea3aa1411131245910afc0d9785ade16ce33e18724b4705652ac6ab5cbc02a275fc42c4b3a854891970c1d3c74051c80a0280b873630c14e594098a847caf66c15d415029564fc31d5773))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch866 : ClosedState 0 238 (0x400000040004000000000010000000000000000, 0x10010591119510010410000000000000000000) :=
(br 144
(br 92
(br 103
(br 138
(k 6 9 0x3a9a4ca3490ccb863291a55059ffc62831503c14d683d5c13ec9c85a7b26d02792f1d6b5b4246885faa6bd4d873b27905)
(br 168
(k 6 11 0x2824224511423da3a8548a1104cc80767009d72f56aa82cf110677ee5a029153f0c1503cba8a02cdc1f905048ca22f2354bd5a914682c1b0781c0a714f89)
(k 8 13 0x77c2816b12c8a520d95a1140b5a980bde1ac361f908ad61bed1bde846991d60422e21de54153bd7829950ff35ea62bd2a1b29bd7787f9014ea458108b88fecad2b5c44f37d902db61950c0a83612b455f3106467b61f71e6e279110052d674187b6748955c7c4d519507e256fba7df84ec31064e75150237170ce91a0b831d4c4143db38abe6ab3088e7bd501a91470f65acfe23d84fe20d458d96b754f0911bee91059aac23282cab2890251d76a86f955f8b3a7a282f6d09dc4559d1139)))
(br 115
(k 8 12 0xde771480a295303f2ed1b87f77a02884eae21b902e3b211ca483389d8d627d9cdc837109c3dd4d903f21fdbc831e903ec8ee20b7e2e83cc35f829c667329082d43164ae3bbc9b83dd45f0cb4a8d354267c2304c1a39ca5f06c0a0f03ecde47f710c793713f621faa029753c2e6c0683f42320cef0c189d89167419b9224e4f75194a948b39086ff71bc6ff74f13c4faa162faa45f0b0ca09a9308caa94f830e2d9d7798168dd59f4739)
(br 121
(k 7 11 0x7583c31d52421028443433836150620f0c1621106593cd68451c166c0289d9c422484ece1dc1e184f6a89d9c6709c36142c1c415d427429c26f4c82868094f0267c16ce8e720f30a12b52144b33c1e184233b85b2720a7e022968e61c180a114901dcf82859aaf18367bf)
(k 7 14 0x475900a4eaa17e4f33338ab0d6a1382c18b15556872218ab39b6395f0f62b063a8837502df85541ba9c95a7e4e922ea649656828159112c1f0605ae8795d5683c166c5120c3cbd4e8d7b27105391062a7e42974852ecd90a5d3910b027ed2058d67175028ce07e84f67568a4e25f41e18912a94822e22ac1883c3088157d1cf32f93c2ce435ec8e4816d3f270d))))
(br 84
(br 103
(k 7 11 0x58a8c3a8948fd4f09e8a8b390cc1803b15189e3f0bfe3306f22b6c4569f8e443238cc1822ea9c8fc3346ae11fb7e27f4e4569cfb86d81289ecfcb4278fecad5715c231fd8ae10db436231fdea81fdeaa79c83dbcab9862d90d147b096d3f2f)
(k 8 13 0x2e05abacf22488586a9992c0a16356fc322e5fa7c182e0bbfac4b20b96823391f9ab7e05d87ee33062441cb20e24a05bf0c8e444bf2d00a11bf2e4e47e295fcf211198327491467f4f89f062d13e497911bf19c5708cf82c590160c229232038140b015255cfd942d0bf4910593d5c7f016fe02bcc18837fd50ea05834f00a3fb245c4057911bf06df75909fa2480af3ef064fa44446479178b4471450c9e0f17ab9f80b5902d5c671138c4f672d15c0bf70880b1fdea816474f833945))
(br 80
(k 7 12 0x1c0b830fe0e27c182205c193a488349058b5940593e0c222d45054061c83819910581605c1df827d09fc1ca3570ba3227dfc1a4ba80ea313e0c279fafcb5941524416062482e0c4f2d4510e1610a78167b1ecab4a769b59c5736a79f896a50b8837f27fc65f14f190fd4222896057557ab0dd9)
(k 8 14 0x16a0c0a1127490db4202bf8b43911651430636bf8b40781472a6228a08a3a86cdab80a22bf8b6fc053a80a2d6522845471d4349e2d3900a451b597ac755719a1d90653b5179c450348ecaaf3602dfc75ad15aeaae13d977c15eb422ce3aa480aad2a43cba11458ba421a10974228bce321177c10b29762145570ea656f194245d456d3f01c6e2c82825710160c0541baa48421b0060a1f901db407089160ae2ca0dcd63282ac8b45f32888050d87e4db06044ec65057145bf79))))
(br 92
(br 103
(k 7 10 0x218dc4b16a7f4d50853c6f8a038b5575a168456709627869e0fece5a22b0d3dc4d52f244135b362ac9e8e55b39562d19d869fce199785a21b093eb4fc35414f16a84bd8340948809f761471b25f929b44228259d866ff013326b30b0fdc03ed9d863a9be557e2038c2ea2319d1ac313d74f39)
(br 115
(k 6 10 0xa423210b57a0a5eba8b14706296a9168be11ea93ec42c27ec44c84430c4dc9eeb36014342302862ea9e09f62262caa416d205964147502cc24fb1234739)
(k 8 12 0x26c4166c23848120a724e80f41849378a1e4e416c44d82b17bc28c88d623830d67223d4898a8b50e4158bde0ff140b6210c1f36079f81e722a920720a8e4910c6f0662ea1084bc3068280a137519c494189283c37503c2607c285892424284c79050143d0784a5a3cd89221b38842c44c06109621e0ace1600a672983e0dec8343c30f356099841655b1012b50da92d40a968e7e4189202a0d9fd4c30f06a82b3a142c3411c292c060f2121ac3131761e0693e4c32305473965)))
(br 152
(br 115
(k 7 11 0x1680d130774727fa918626f8a09bccd8ad08ceaf14727d080501ba80acca389bc823b9355ecd756b551d84e4588c4ea03db516ca238a885e454a0c5bea00c475a21b905ba20adea743c03e53aee4cde86215790dc53f)
(k 8 13 0xde0a09cd8a113392842a02842262c464db060fe8645e44b00e1d5225814061e8841e27629b00c267f8a18444a7050723f7901e72c22a0a87b629b1f87a210bed574f8a9238cce7238ce5e4e3610063fb901496254d9be298ba80d9b02623470cd08057b04c0a1a098151c7501a0b16210880e0504d08c80d0709cd95602516cf427ef208906ad3f6111c13028683cf5026ee10bc8680385b90ac428b0f3fc565))
(br 164
(k 8 13 0xf3060e744f2b220f0cb4222c8f3063b80c44672582510d085c0c509c8ceadbf113175044ba0f0192c5d0792e7403310643ab9e9cbd089e4647f6219a0dce72044647ee78716938681881ba8e118818b48c01a1dd47608928115b419c938b63c869522f08f44f3061086cb4fd142d08a9c3f819e45a1388df85b4a9e40cd139d6d064e233920c852d03506f20f16c5b85033f65)
(k 8 11 0x1c561980367951c88820ce44a224e9278b44fe2b1688375038724e22ca1fd64278304e725a18974252711450da321145d1386ef8b4e4618c5d42d0ac5a6a3965164398316a2dfec80fdb686b8107eefc310e283bf06473ce4e92189d43f1c9382739df0fd4e2eba8722b27e70d0e40189ce4833f6d1d4393f064724fce018730213c184ee37e8a1c4e4038de4e72039fb681384a0e321f901dc40189c0fa21139e71d46b388e2833927106727e0883dfb2bc8b22d1064e923dc647e41b56fd943d0f472b23a8fc73062d4561)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch883 : ClosedState 0 238 (0x400000040005000000000000400000000000000, 0x10010491118410010410010000000000000000) :=
(br 97
(br 80
(br 152
(k 7 11 0x22f08052c1338a6ca63aec80623c995244020e25814266708421030284da4a5245a49512d537a6a8a4fb0a20e09bb9b224a451be611e2a5802490967737c8f4df22d2118460534d482623951a4814c9aa58d2ee8b3a1190625944cf22ea4880da42345b9)
(k 8 12 0x7a581e740b3b80a3d092441e6c450f49c2783027914b54878eea90304b6907c883dc8aab900d62ee1d646a4834884f3a4189ee41cb76290ea93b8eab70707c81e09c1c06e49fba22580e16c1d9404331308c0e43bac184bc55b83b9888f14da0f901e83c59d19c02191181e0733b92700f4b5b0cf34cd0d43c7b0e8a5e26d6e0a4d8981301c9677919d1250623e44b27ebce466c2892e46e5d42580925a4910c44b91b92711))
(br 78
(br 72
(k 6 9 0x1d8720ca345a901313c3db8438703010071d0ff80203fe0e3a0633804871d2705fb8700d2c0f063b806968ab6419156ea51d48a0618a06ea0d4ae06d2450dac53327091f)
(k 8 13 0x91f2a45b49e702406d11a4b94e938880513806051393f5e6ac0099a1c52a3406920ff8cc7e864ca51d63432885e40c13f56c691f090d33a3a88c1373ce125d40480c7da6855c4d97ec011d6755c070289c06f20ff3b1813f56d2c13f56c1d5209c2fb111955c454884f1aa927ec3cf82200da55c0061d521f572fd812b72dcb787111d49169579d0cf0e0101203932b8fd081209b2891770483f1a3781ba80628c2645a42349fab60106f096d1f2779df))
(k 8 11 0xdb0c58ca900ef8ae791e754573cefcf81155c753488ee6a76c31114699111d4827b73686a23574d80ef862043bed2218749c058c0283e4950380aa42319d52ea6919c9c442a5d64401406d20242f2245d4ca2d80b528aaf3f0e04e66356702627331a88d6c13a188c66020750c018e8063eea6521c3e10db46af20727310b6620249c8a673e09ccc07e1ea4b64613914d41f28c744e45312d2f)))
(br 115
(k 8 12 0xad2d9733e0b0f9720deb4b649058ad183f0f0186e270193eb501f2b927e87e89729fa101012779b2d43372066e6840511a1c0288eb409018c8f87a2711ca93611dcbbe8c1883018f90e1605f27b8304e37c51516c62c519c6372073e5e2e61c08c7decbc91058020b430bc02a3371d44631006441649b9b50943e33c185c9b90cf7221eda42e8c430988c06b55c9b10cdf7b57002319b00462ae0c76ee61c03f6db42191cd811b68d60f9762eddc8861a4473a17fbdae55eb43dd486a230b04f0e7b312f2d)
(br 103
(br 78
(k 7 11 0x27110380503888270388dc8bfc1181ee5560be4867b17fab8b6b116e1981817f92aae956c44528bfe8c132189607dae41c058c1f0f6b6139ec7e0c01ad87e8cb705f26313bc80ef8c61d45f2633d8f812b715dec770989c2a0948c26ae027326f95ba941c3303635b04f6e03012f)
(br 86
(k 7 11 0xe0380e4c032fc1ee4936d80ec603dc86e635c93f7449b0664f260389c548eb0e6691dbb9111362ff10c4f26138c42721c8ef956c6f236db4439b0a501cc61c07a36184e661ae5d8a47b7725a19f7c3a87ae45f200a35ceab431466e2da1d0c691a41c1996a8c8ee76cb107f5746016357)
(k 7 11 0xa3db04e7b31df019adaa462ae0cc6d235b0d2ae6d31b9db0d45fb16c622189c05e418a59d6777c51858c4112b80b1c39520b06623db08ded6c2d888c5273d8fa8cc4198674616006ea273301c8d6c4b23e4460212d0c03750f29ddf03ec1ff0731632f)))
(br 91
(br 139
(k 6 10 0xcd0603a0f94072e60c48dc888c6f35a09168dcf883a0c18a443772236a2e41779012dd7219b43269f7907007260183e07d1b927de60c01c98ca83b95a888c8c5b92d)
(k 8 14 0x1141df8c63d8884a2bd5d18f663b141d68c6b951812ca322d1b9f10741817c9b84ac64884a2f92476c4b12b1dc888c69d163228312dcabda80601dc891574f8ee030be6d4dc833b0b92bbbc1bd8c831630f6aeb9ad2d1ecce2b9721180a62c65bca19d5d260387bdb2db90464ab108cb40ec75a038ec673714a3d076300c221f88d5c03f58c1ee6d43b15d6a6e4193eb9077b1965))
(br 121
(k 7 10 0x4182e16c1d682d2541ad80391c284e66164f8665a0210864212d0080958cbccc32b6419074a09e0c667c139474a3600c4e5e0144e5e5a66210b67006770061c27250041c5c0305f0a0e010b09cae09ec45b2f031730a250709cf6033e0f7062533d68b912ed8f3bf0e1287b5b832f2d31)
(k 7 15 0x2e02f51bc8b81b382183f42f917250148603f4ce2da58f20a220292c2b4c6f2575125816c44b02d2838ce4ba3911be6fd066840289c240e03b15180e27076c6060192978f87bdf03eafb60f8c8251712c2f99105dac193631ab883dbb918c633deff2812a0c3f73b61ede77e1c0299e0c7b0ec4e2e251f2f2d))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch896 : ClosedState 0 238 (0x400000040004100000000000400000000000000, 0x10010491119410010410010000000000000000) :=
(br 103
(br 68
(k 6 8 0x237c6c5467f08818a7fde4fe05f6a51b4880e052e45f6630e020cc461604e16220285c0c03ec46160e62038d703ec1cc40723012f)
(br 60
(k 7 11 0x6322e05277640c86e286751a36b4031901c4b0691c380ab819b15182d8145d860182e26ae321a01f6ce33a8c218dad00baa5787104b74695c5c130383ec6405e4035228e5280d6eb60b81f602322203fe8c88c351c334f007e8c8bb0d6c1915c03c523012f)
(br 44
(k 6 10 0x52c6b0c1084b8d357901006b40d00817077f04d162205d5a0e0bb0c3452ad8262703827161b0b1102c2e41017919)
(k 8 11 0x18da9d07190170283834640381402841bb070fcef8c80bc8068bf40f94b93603ed72da97006741c5b01f7b6df1319110162e90e06ef8380988170700e2e062d8c4440bae81a8603ec1ff0701192f00401c061c0b8380e0232fe0ba62022e4625b008bfc644400f72164f01d6c072e49c046464838020f90440107b9312f001877f0030eae09c64444f1fcd6270b04e2207f40c135711ad8961a10c621b270540646025f8a2fb))))
(br 109
(br 172
(k 8 12 0x1088c8138099801933101c640fc9a97800f8d681b6701d266246802675b3e1d46c6203908d53c0591c02362384e02660580e27933124cd4be840cfc6b4211aa786f3fac73407c30345c1386c2c442703835b7130119e70948b02726253ab6998ad750078d2980c98d8ad2d4f93c130380908012f3530c468385e062e2d8882703d2893270384e342709c1edc3b030119ab08ea56a8d813013313c160980908012727c172f073100b2f0135bf)
(br 164
(k 8 13 0x27330fcc427018c9784708c04bc1108c7e750fc262327d9797eccd1fcae2d00cf825429f802260d8cc4b31270048cbc1f2005fc0157088bfc5f63a95a4f00464fc130649c1b459f82a12ab91832065e1393a7e00919685e00c3802138f8c88d585901bf82711ac862065e058884e131196df8210301b07f81ba80b37a0481089d80cc40b1b2705a5733094ea0195c2c6c01211319c920105b5a0136a2ccc15019090a0081988812d2c80c4f4fab8d95e8a964ae03011b3f044b20cc968e492d2d48e1a0fd5c8b1cc092e1b030123a1)
(br 156
(k 7 11 0x17fa7402d749d0719110fc9d331875a423105d8601352d1163f904c063ff094060ff0c54c6903826761a92863263f17e803038c80e638e128cc2709c3c2a11018c8070b09e4c7e620f907e621399a0e3212d5fe0a81c3f26a0540e320f8ce4b0135ab9d2f)
(k 8 11 0x2607019f066025e124547f1990c042202c02736b660160e5900f1602fe0cd6431072f08c66352d0046223362ce84b50fc0602172f168290980836130fc0c5d5c139988c934d8c88803b501c5a09c0743a202110b423119bbf9716aae11014808c81319b5579d05a119bbf04a463513c16ea058980b00d68029e7e27f9403808ce2a9e0ccce2a5194b863301ad13c159f01c2c2701b5b3a1d9))))
(br 121
(br 164
(k 7 11 0xda1b470c40b1b6727d240c188bc0cb20d168280b6d0eef216c08b613e415644cdea04bf9f03311646c9c1682ccc031681e152b80c2c6c420b46d24509996a421a260596c3e02cb22d812b80cc45c82b425a922ad0e8e1f0d23)
(br 156
(k 6 10 0x587c708061a969d8596c014bcd407191f6708e5e0b814223205da8680716a78236a87490b24e058380e060440e032fd832bf790531)
(br 172
(k 7 12 0x4fd68621ae1a794a331a8d51b19a8c2c9e1aa383b37a6457018da2c6a0a625e05a0ace2ce191ac319d6803052c7342e1101f0c110b868cf38168f96c14220cab45c17ade188756998840189c5c2205190d00b5a8749ab11c2d468352f0b4fb38028384635241de341cb20331bf)
(k 7 11 0x13e2f27c5ebd1dc462481e8dc8161f00c2262018b422936603964491116cd8068280cbc22016845e0f96c46cc2f1680f9119b04413018b8b61f23924155c0ec9c46189240f44b500c5a0a0580a9223662c8b431119bbf9715c1116813a488dcdf81882b381a8e1f05405110df2d5074916412945243e0e13ed40c0302c9c46e41241b6b3e096d425ad0942fb870b57a1d9))))
(br 97
(br 139
(k 7 11 0x12223a1b3066016459c3f02d2d08b57519d8e163fb9d91aa5e910665f324f8665eda357383356f22b76c48d88b67c0ff85c0ff9988cbc2d07f7675870c8429b40cc4171911978bec3b80c2200db5e46446bc8b644391f9d48eaf140bf6e7197f0c50ead2d0059299064310bec06e4311a865573a5e0da76051979b7)
(k 8 11 0x118717ab45548da93a438f155c882cb39fb5a1d90ba031913f5a188d4be842100db40319ab79039b59f0ba1f31119783225978312f50c38bec1307e64ee3f08c0c771e40e46af14a10468e5d019784400909d45305570db3e014c46a5e294160319e72b42d01b682a750b8bb4a77018cd5bc817d823570e30c0a5b5a05a46d409814ba660fc0499648298978da07c80f3a174549d072f688265d1100217132ad7421057919b769))
(br 91
(k 8 13 0x43ad41c4f0300a0f664f93d5c5715cb6ac030a5b57f12f66d9a10702548cfdc889725b7e13e844f16df8354896d5bc82fb5584a91058214f05957220601894ab9105abd1812cfdf88e289f072de710060746e40716844552180d98062d0045a111a2021116dcdfcb9562050caa156441e8440888860648894160e05886062d09446fee7642546866161fc881cd08a8084a430308848ced582e432ad088655bf2dc5006077f2446a5b6e16ab50e488d53c35e70023612814eb2235ab0aa36310051b2235bf7927)
(k 6 10 0x122ae1105cbc912449f662f4bb221fc315b3e33a782e818b8d2171f2f790960547162875905c0d9c8725c887f16847b246940151d642e1f2fbf))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch912 : ClosedState 0 238 (0x400000040004001000000000400000000000000, 0x10010491119510010410010000000000000000) :=
(br 164
(br 152
(k 8 13 0x17488849b2325d3a08e5e8414188bed56b94e807ca752eee25a13f0c44213142623d909f92ea15c91b2922068f22fb0368464010690850cb909182604c072e9e1183291108980c34fd0458a28b607ae61d249d410cc360dd04659c36573060313a2603c9191188434953ba5dea20878991302422eef220d221a4912cc6e45f62393c1a24835e411a443676ac313d84b0d910623b80c36c556251dc063ece25d3c0f8c9b8264b01868ee030f41a175)
(br 160
(k 8 11 0xc2520ce744bf2d2304706387445e06026fcb4fc0e44ba22d030e45b021185098c2819fb2806419674412819784a3b1106c625a2841c88df98b290659165e42206efcb524058fec45a21c2c7e2fb0679c349cbf2fd43a224bc8170f98914bc68a28f2930633924bf3159003b1452fd9c5b439237e921992d42258950367bf311104e22175e4222fb1fd6a33a46c41fda10d75)
(k 7 12 0x7a77110a82e0d108181e030a83b034183744a12f3f132035912c341483018033c98806360aca1e4340a8baf21a7e820160c3d1112c5d489e814343ca48a13b310eef2a10d0375102822050454f24c8ec4920c0882ef060b96cca4918818ca5f9892444209ddce0f94e8ee4b55832834218a44ab6d790d27)))
(br 172
(br 109
(k 8 13 0x1e1bdf0bb073586c679c10b584a211bbf08319df01233ce03842037e6e128841084dfb881609018661a3a8ee0c6f3f00133849bc2b424187e6fdb41b139743f0101cba1b0048424210dc4cb966166021efe06d4c8300d9802833f7b07e13011241c6d45c19d812832446228a64a636024e024643348886ac04cceb684364c2b4ce2c362107f0666b783f67068a87e2e41848c81775498844f3f24c3f35612807192109e0e064429e26720384cfe0d9305dd4568697601c2e3221134f3fa157)
(br 121
(k 7 12 0x5ad0fb397e921381c4b82d995c839303ece13a3e197e923609d6457835884e7b11334b9114908367259d42703dc8de181e111c80e1302c58684995f551c3ec319d0a470d334857f49a119004754900492192380b1a1a4209c0eda970e3be3f8fdb4070d8ce0b2f66339ee4c7b57005970709c44031ec1ee46793bf31)
(br 97
(k 8 13 0x3975be42975b410cb90a5d6db30840905570240ccca2c5d6d6748c9812852ea2c0e51c250a0266574640064e1c3243ce24d1649b69980b222382200c06ce1c86ac49b39746f4680c0795ccc4c92284660cbb322e88e58926675b432215b432213211ec832eb395b222ea46adb5d4975c81326024e3ce1cdca4c649725ecc04ccc998897b349aae440b3a8160e0481e4c751f8132766ab6d27)
(k 7 9 0x12e1ca5c0fdb6dc88e279319d22ae01c07023381c061fb1640e05b3244221981564170393bf022321b10aac11bf1b4be07c6436ce91a1164bf910d8760b3ab69065593106dae7204e283bfb92749))))
(br 180
(br 160
(k 7 10 0x16390e44a920844a39230949d140d9388c0eca27872df3695c64034e64424434e59ed5d4418589410636ce222c839038959c44c5d41c8f40d061396818b3ba8253127114501c39d11680e271165bf)
(k 8 13 0x65084390283e5144410da805108688d582a229040c6d0d19c75b517d037e0388a4a329141a0a21711740d21104948303bab681f272380e0332914846b03ba8317513c8eca01a2834165fac5919c3406da99c2147450ce8eca2219e5d5a0428a8f7e5b4201448ba886d43410815148226cd6290d754fe882459d04a39230988e67050261a4f294ce16250e44a0b8541c2632820691d942d49e1b2227bd8098f436d5043ff9ec8e0e6d4321a4f6775a157))
(br 68
(br 160
(k 7 11 0x2e0633a4444110051203a0cb3a22d0893a481b5906c0c108085d121888c43a20e1096885311088b28b28300d07a22c80dfc5906c0cbc18938887e35918364e5a8a039221e81c72ce222444400bf8e239d11681ca98d8893a488e4f3f81fb08446528108dc7ac090cd9c33c327072b2138898a28b21c8ea360644b441c1b1096836039d4c44222ca0f9)
(br 144
(k 7 14 0x2fda2888062c9d524590140c0eca41964068a2282407908fc050400a087b010cc428e8a5a084628a23b288d080559039422d0bb394b9b684017f168911186d4c449d244b9b68403989780e1b36bf8b49b11650729736d08360f06cbadafe00c6c0a0f2f0da8e5a3ba2c11a3cd88123348854c451420db6847b27978b40a8046c1e36d080f6afe820f9)
(k 7 14 0x302a98064e3d86255274900618884540506590310d848840409832cf5803312f17cf6917f11c05531388a28c32499c6c423d8064e62ca06602832703f01a117bd86214c1c7e27017f41)))
(k 8 13 0x1235a210d01b6a820421b6a19c36b6842083695aa0021e82665e22848daa1cbf6246d684344406da80f45208661a5e0820e0324491210db5a104e1a108468e8a236604c4621488ea48a39220a21690d0461a1088d1c472444621eb11fbc1f21221b6aad23d08593acc8eb027701644051c918022d3b90cea288e0691c1f2a16503e1217a285d4206da87ba19313aa101026030db52115a1a4f3f4157)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch925 : ClosedState 0 238 (0x400000040004000000000000400000000000000, 0x10010491119511010410010000000000000000) :=
(br 128
(br 80
(br 97
(k 7 11 0x8a2ccc04d068464a30780c2223ab8ad2e9be42734aa8ba8f4322008ea0734c894206420d674010cab86610a44759d57ab0411cc8f882741190823220c8ed83aab80e46ac191a97d0e2891115c84254c88c935189780291112fd862350846a022cd57e68712c0213411919a4301afe4abbb91a1b7)
(k 7 11 0x284a9bf16e820cd0427152dc1d06114955124676500d14830382662adc9c05045c79df8430184429b1da36e0f423c42203bf1722703c5754916e8655ab8625b9435762065fadc45140711d5c224195f143f83a0c271162df80781fa24e0e11b74191))
(br 68
(k 7 9 0x9131062837b0064e75914920c0200a0f4404c180c0efe2341c7b8301f6b92580bc803ec6662becd3d978e85948cd8b201007c7440148d081d912441c48a0ac83310c4f2282108e80bc83a170828e279111ad)
(k 7 12 0x1560f2b727a1410104147a13117114ca03b097b1391de407b741106ac7c2e916e44109ee71403c0a5d094700bc8025891c4c010302974199bfc9eac0cdbe0ffb38f81fd0f8cc198bee1c0434b3a1c3307fd051e84346519b620cd46ce5b66a58686213814cc745c84ef20cd9cbf61a198c476dc4500967331d0d533790dab4f)))
(br 156
(k 7 11 0x1103a481b8ec8e508c88866192f410b00f420084514a110c8e228322174629104462768e0c5540216188283f83809083b02974422e978125d112fd8ba0041cba524281cba76244020e4204a4416846436ce80fd103e5c076da13f0d)
(k 8 13 0x469e01044270755491948a174dc8e2709c1c338300a08582a1283892ea0184514129384a861d65c729e4741910661619008198c8061c0b00a09e247ec8d28214166873229e0285d91750e43593b69f80242ce1a2481125e85040108a2c88215708827293283e43a81446192f0148a23c8abce8462110449871911ceb23420882232ab83e4245d48aaf3a246949e10b3d0ec86d5800aa60d246522847e83e423f41f2fe0cc1f25e188854a1791cce85042c10c0f427549017c91c44fe0f91fc9e47a14100206114591bf)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch931 : ClosedState 0 238 (0x400000040005000000000000000000000000000, 0x10010491118410010410010400000000000000) :=
(br 115
(br 172
(k 7 12 0x86d20515b560490c5a2180b08094721835cc735695af62ff570341380d6c983b2450cf64193d68433dd4826270109cc4b402a18160921886da4ee6098144e1bbe0a906767b016e6010260c9c270286cf875048be4571a8fc0b057b024a9694703eea090146a408d859385a33bc5aae6861f8144e350d2f)
(br 152
(k 8 14 0x200a8c1f5885d08136510824ea0f9e82de35e805a67423098143f02b38d46f6907e84ad0eac23e3a8fc0a692d17f8260528c02d2a61a88461a103ec2ad0fcb45fe1ef606ba300d698644b55480a233908c6a961f88ddc2c0de7e05a5079a42c4e8542ff3f012d1464625d846a094b08dddcd0c2d025cc6491814351cda42d231cc5a86028e6d2a64fb2fd816490f812133484a97232d08c096907cd5ce740b0f812e7428e13ed424384c1eda9f9321f05a50540a16a1c4c3cef0e855421182675a4b5350d)
(br 168
(k 6 9 0x152d53f060d205ebb50d17a9525c1805bd08e54054b0d2b014439107aee07a58d272123b9ab984b7300a1e3e118146a1a5e0f83c3d0d81eead22184b70c09e9182ff052d)
(k 8 15 0x1196802490042c9d0d00aa925a8c021612d0f3a1a5673046051f93ec78919e24e73bc4fe74b6d4272d4341d89e0c270101434ac0d1573a4ee73e2a4961609ddc96e61d9ec83279f0124e41bd8f80a27274d434189ccbfe5a5e398b42d6d0342586959cc2725cda7e5b6a06896e6138146a3e1f9697db8326d13f061c80839b50dd107d462487d3f064f87c040f8c86d083e02d2c3f06a30967e43894961f270104f2a4ba752c27770d2b04e7b9f0687537e9060d7b1f2f93))))
(br 103
(br 160
(k 8 13 0x7149906170c4323eae16a942d65548d85ea3068b416b885a8616ab84b4824cae0c023a8cb62015716b083ed5568b4bcfc1860c39032f00161318975a3197e48c2f600585255cdb5f8bcb48c0beb614046b76e1cdb56c882ff7395a789897b1805a0e5d265618e541189695629201570dfa5e36afcb5841c2ad685679126072b610cc183430838950e02122a5dbad1104a1f1707c0f5a5e2d27)
(br 172
(k 8 12 0x7b1cd5a8619cbeadab083757b238e62d00a1b08ea30ab50c5feae78aae4c138081227310048307c4c346400ace261a42a44ce860484c3f757b20c26b7022ce019d2773122528061d0c0127addf024094701d0c04bd8121a014ae128e56a1b48190d015edd4730c4e61703ec67df1f6692ec536801df730cea8e6310dd6939784305da44c30ea8160ff1780bd502c1f60997a58380b1110dcc0721978261a4e0c9575a58b081637b3b8d5ae609c070281989bed7730c416a91b2f7563)
(br 152
(k 8 14 0xad00a18262347012322d0d1b4a629e4b18d2231a54c0105f9ad5bb36844b1008beb50c6737c5e32730d0461301fe0184cbc1db49901ddf24253a84d4c9b3b8144613bd630ca09825a4468e03fbe321ec7dcc3451b9ab50cbd2b76cd704c477a5ec6af927d84607b483ea3750c4026119c5280ac586b50c112b6c407098e2eae608eb42746c62ff0912389b48126936c5e461181d8c070468ea3130d0ee5111e48465a3989a1a5869612445112b0a182651028e61ef63986434771cd84232f63759d)
(k 8 12 0x5fb096077301c4e5b3bbe0444c430693807c9580ff03edcc1d8c615680e319b49cc43f138960a1398c1dcc0707c9c64bc2d02b9d05007aa5f23354ea7e19a5ff6a84411ad9d272f01401855cc8c04d5a46ab7313baa5e4ec78a0884b131185fb077304b0f8c60ee604a44b4bf608c0a4883b9809488396ceef8436911831630700462ed1d47c14bc731686773246b50c7316bd8bfe6c06866163109eb444028c60e27ad1dc96b10380584acad6aa943197ec2ff312f93))))
(br 97
(br 139
(k 8 14 0x663113a6a384033a576a2ae744720c123f42320663f42df31812c0fe33a012bb52d44b0387c64bc3b87a0f4b0f81e75cc00a196db899398ac5b6a15cf9b6ab6302467434197839d5b1a7c07bb8e4e60f41eee318f52c52f8b6e1cac432db518d9a1f0e4962d2ffb54be7714198c7ce3203cf8470f8c978b43d00ce40e0381e73a20c88cbc933341c013d2b314725a00a4412236b721247c8e3355867ab630cc090541cf8323ccbfe2399fc5aae65e20cab4373189063201df79)
(br 121
(k 6 10 0x38733f21c8c0f060e6aeb5439f80ffab8f48c01070319d06472498ab7ed18d6e3398e6e64d612e9466310cc98285e33b98e619b713223392581e6c4923821670ff821676b5713)
(k 8 13 0x3e472441c933c89137ab80cf3de018a8062b9e44ec4050040cc48403016450c5882962031f05405314728c863d02c8848670346952a35ac8a0c1f48a0e74190323e6f8447ee6cea938c9dc5b5b10264b3d07c14718292e4c1f48af4338980f8d5c4b0f83e0883d2e77149f27dcc54864df26fdf1ccbde7bc5ac18c5b554c89061e8195254bc82b380a01ed675424f98de52454cd469bc0601bc8a3679101433daa5c187bdf6d8ce7b2f1f3175)))
(br 121
(br 91
(k 8 13 0x1684e73b504e573e089623b80eadcc03fcde3d230296b18094a28f97183b187a730881ed6dc01c5fef6118140ec7360280c0280c0127b1951284e720564ec2709440ac6129aa3f517b079304aa161026056fc80aea3b87e0f42098fc3f07168bfc2b1886c05735304c7e1ef60a62ff030b54646185cc461b130df23d2340284e9587541d8c1184e7411bb896851d5c83073a21cd08183d0141958391291ab877271115af6046d61457027a5f108dab1833588050656009455d841c09c46c62ff6d84633bf2db9)
(k 8 11 0x1ec4e636adf0062167008033f0388e63050b40111314720646972020e4e622e01cc4ce0fc4ecf061380cf8034701e140280d0cf61681c9c04138082e4b46c8c2d2703c2e182a0289c4405570c466060184c9b05feae0a199396b38582581c2e14270104e724b4709c0f0631906f60292d1c3d0396a9f31e293988b13f138264212c4c573f0ae0f4b15ce4140f27f149c2c050f6ae7e27836773))
(br 91
(k 8 13 0x2d9d3cac42a0380793833b1cc57250623e2d5880a0f06f65885314d1f2e35eab82273c517f8a357088c2e61444aae5b3a11f2bd71abd0873690840c0a016b41de58c2581e0c5a168f7066230a44837b00d8ec6e42d2e41c1e9885c795c839280131172160f0a1185c31811d447c61e8eeeb8607e4cf21e8e6e4ec30c981880b09eee41e0cb55c927424fad4ac9f7900831bcd6926320ef72b7f1b50711ac6b5735527)
(k 7 11 0xe3e07c160c1f2445a1f8304a3e837bb9007251f05ace6d9ec7c3533b6d2e0cec55007e97818f80e01806510747caf58b22c6058a24a13616970600d9c16cd9e41403518b546450c174187c089ce7714398b674079f1558d262f24c1f2f837903e222b6443e0e2d2445a1f83b927))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch946 : ClosedState 0 238 (0x400000040004000100000000000000000000000, 0x10010491119410010410010400000000000000) :=
(br 144
(br 115
(br 168
(k 6 10 0xdc3610d9dc45e10c2cba5b4881b14ab88702151c4521e129fd025026fa7c092f0b790466e1d91ce42cb3ae91a0b0502c0b751746e43090f9d)
(br 158
(k 6 9 0xea1b91c259c096519cca0589f67370691d5f24fb02c153282c5f23282c9c0b0d194168f42024dc1a2709c760f0ec1e17d27184eca0b07d80f370549f540930994ce0b479d)
(k 8 12 0xab308053ace8eaf25e1093e91750e8379f03ec8114a2ce20fe90b02d1a014707cba112f2fd801408fec01b3845c43b1b90c8eaf927d224f85d087510b38767502f1802029c67c2de6fc0f4a81e2a0488cdc329c4dd2e4204948b2409ac2a5d0b118288e4322cee6ca74540fb8818ce0b79024bb0b0f377503459058f8816b00c22e24fb0341742388150db703fa16f207c14153701a43090f9d3b19)))
(br 103
(br 184
(k 7 10 0x5fb111842f1ed847fa0a15c1e123a823d90fe49c54ef2981ee2e1050a201271139054220582872711e4143b468784cd8050a9180a9dc290c9c03ec762703d0c6e9607fdbe1a1203c24e3057519)
(k 8 12 0x3a8430d8a88602113ff8bf050a846bc114b072a61fe532e20e51c1a37d90901607fd841440a18081a3b218ca6e126486db22a6c9c444430a9d4750b1d47504f1812750b1d412112f811541a11a5824a42704812eae20a8440208a586e12ca9fd2fd875910087e9b091ac2ae10d8323f693b85936139fd6802cb8fc9c0575014d670858f643e31b4bc26041101c1205191fdb83a8c8972e0a0dcdf7b19097179))
(br 121
(k 8 14 0xb6191ce4d5bf30c2201048c80985028ae967e03e629f05084042223804091f9b1c80b4fb39f94a1380c0b2ca5a7c0d09671902c0d9f23867050880a1b091f009861d90d9c1b0a4fb2fd88e05b0c8e012fd83e2107c038608b542c014739003e2f3bf04e925509c8e3e5b83b11670d1907f606ec94c45808a6af4582cb80d856d3fa1004223383e3fd052140b238280e1127391860b2399c166c06c292c24d2adc0d67050440d0727199d)
(k 7 11 0x50b047055910b387c550860a10e44559c488ad6805a11653a72219544302bc9f8ce324e920c8b15d0b0c42a7e0280a09b106417de02c14c40a59e440a2a488120b052eceba82205828c323d082f46e19228d479d059c89736d08d6b7793f36409710096705025c405b779022161ffcba1f37c459c3b1fdbd0839214ef0d6a0f8285239028ec240b119d19270d))))
(br 152
(br 103
(k 8 13 0x4c468a168bc5111b082881132a81f61178b48f14b11681c042312c1462a59dc7534bc89830b1828041c7fa02d67489bfcc6789797ec4319c02fe7b17f8070fda042f13799b0eaf60d012f60130826751197a380ac67200b140a1b90c243c9b8121a630739c09008bfc5f6210a8cc61bfc2ff2be7deac236287b23c302cf60a37cdcf6123e326f85fe48986b403e745b2ab57c802c512d3fa07c81275792f3f)
(br 115
(k 5 9 0x1f0508c844fd887c5aea029d47fa12c0bb11687cbf617f82f7509bccd8ea0d0b4c2b54739)
(br 121
(k 7 11 0xa42cb512c3f8aea2116c4f83fe16ce05b0c8ec208e16963fd0505a1f3ae18848e02ff67050982382b388e123e17360688441bd98f0c630685816011d409d52f4739034420140d4b0b40d9c3e163f892837b0b50f0c8e7e2140d130348e9623834c6721fd0dcc60d07036ac091060b0504b382ff30a4806c431e18c261b1828040d091f19)
(k 7 12 0x39024141903c96135a881394d864158bdeb10e4831903cfc544184814199d016190562872198c84d896a4d80379190562f781fb3c883c0a511e44c543405a58cc168e4151c92048f88e7b833175))))
(br 156
(br 103
(k 7 11 0x6e2d83f0b00b3a450cfe7b00e191f8bfc3f79004327b14c6937799b04e07c70146e03ec1e6c333bbe2e81c6d2708107ce938860f2e098f20a3396c1e6c3707c9c27071910cc507c85fe36bc9f9798a2581c1422c73c6fc799b2c4651f194869603fe0ff178260fb071963)
(k 7 11 0x154143fb5017362c414647e5a8fc0ef0d8c03d080f3b6a324e1a07cbd8ebf03e5e25da8c84b3c898d491059b4516a63c731cec0297b1d1c098f81c2703e385826038b4141f25a38260f8281c2e6c63bf026277726cc6960584e133b016c60a3e4e82c1c641ec5ff3603e4bca1b53f65))
(k 8 12 0x265d0b0bab1a52c42c92168bc050b3175007c301c447c0588898314fa7f43c6f42c5a0f9234f111c3e5e173a0aca08aac2304e941504c45dc03b282205138d190540a1107c0f97ef541fdf2c79c6478b56b411df0620bae5e163a0e4ab190d08c0588c86324e3a06cad020307c3b36074540b0339186fc4f92efd36059c899864700681c71c8593b285e1904d624884ce6945548bb81d3b4883a26236112d620e8f858ca1d4882d3e190375c5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch960 : ClosedState 0 238 (0x400000040004100000000000000000000000000, 0x10010491119410110410010400000000000000) :=
(br 103
(br 84
(k 7 10 0x1720584d5a5f7900b498bdc95807dae45c0997e5c7219055700b932b8286a83e64c2fdb1c11fbdf84b27722efe0195c212e8ae6505039ff59b620072b1feb5e945715ce48c00c3fbae0140c2a0a83bf988462dd28c57c5c8395db693d52f)
(k 7 11 0x1b6068b6db02c620986ef888c89b3100c1a038ff41feb7c44cdf1192f0e30b588035b37c2cbc8d38c2c343c5e4340d7897813458596c46dc679c14a310b48f888803b151837c82f9a35880ed94d807d83dbf8858166222337e066224906d4a44034159b235a0aea35288ad82209826bef21a322b45f5ba50158a462a47cc50882337e8ffa5ff5b192fab))
(br 109
(br 164
(k 7 12 0x168ad8b058e24206588f41f15a361907f833de06ea08684579d00f84036502c322a26088165a1681f0b03310d97e5f9d98ebf2513e1b265607c330b111927094060532ebf1cb08645e0cc3f4abf50858880597ee5c24d09ca6c49bf2d06439a10d23)
(br 156
(k 6 10 0xb04c94db1798413c98925b25a52b00b1102cb574261693998554d89c6b5a83858ba279331079934d979a80b97818160e062156185ae8880e5a8557426270d19)
(br 172
(k 6 10 0x1740613b11892639271745d371741c371693e18075d1289cad338184e262e108945d13858ba4693c98070d96c2c32262a308eace13766ba0d8389c2c5989d7e32ab9311)
(k 8 11 0x9d8e038b406098955c5c4d8c88805dcda85a2e0649d669b1100e2d9f02ecc2b1685d0b119b16423260f9bf0233602c1c062d027f10c8588dc8229dab0b5b61682216b3bf0b5661d67c089185ab9cd0ec96a038b84e2a04616259702c64236c81f2722230c13170704e50a8b680e279d1a4a118d98a24f2e04edb660f911931641d8fe2f5117070944e5b7207ce4196c82f2e4a07023970c88ba82e15135761))))
(br 121
(br 164
(k 7 12 0x12a2f0684a050c29f49238940dd41f059240dd5034254905d284a0b23998844c05c08b4223685a9f31030144a2842c4b8e06c985b7e564e16894108144aae16c089206028844a572e089ca6c2dbf23)
(br 156
(k 6 10 0x263081649a52b08e2605499992601c565e2d204f651610aefc14c46102c3e0d2f3528c0701978130b2d80e131f110225fb0d19)
(k 8 14 0x2495acd36248848e195712432471715c5b86238885a114d85a2488dc802ad67c160e5912444492d07cdf82d2bce89b07c85a2488dcdf84905a7efc248c4b4e4db0433e1088c2ce55c1181c2c399f0e4b6e68764bf00c05178380a232e190940f90ea2208ca2d523a482b29a3e5c2bd2fd847491fe82cb8655c0941c5c030844a0f8e16df866e41729256b105117497f00651490fd08382b050fac83ed52f102511f1ed025149119361)))
(br 97
(k 7 11 0x1de109de15588c8424704c9f5d0ba11624721294063356f2136ba169304c795d19b73bd3a36c31489cd0ec92248cc8840309b68d401ac4679c2e80db40319ab79046162ecf98e39911dc1903abc5750158e9337c64353c80ffb7de4679cc708d227202f1c72937913e553118e16932b31c732223c5a111d26628bc227919ab27)
(k 8 12 0x3949cf88e1f2f19cbe0bd9122078a18b22be2a40d9c112c85df86600c5d9c0bc1fa2e3e0443fe0b4221fd6791610456612abae42e6841cab57014b42755d84465c614e811bfb90540e00cc6e4189cabd0ec80a175195615c2d5ac20e3088922312d7905f21615584a132fd560657a3102459282e46c2238a468a5a10b1465b0b92816a343030c26a2a9884a55a52fcbfb95bc8839228d10c629192b0889b6629c922a5bf2d2749)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch971 : ClosedState 0 238 (0x400000040004001000000000000000000000000, 0x10010491119510110410010400000000000000) :=
(br 164
(br 160
(k 7 11 0xee42063504a5a5a80425e10fe4a620657230a457ad17881091180f84622ece9f80b0c818bf0b1f85e79198302d7e5a1040c1f8ef44f30605afcb5241fe187e19d0858d5a1190d270ff42b513942923c9fc5e623ca747927163a2794983033624918ab88325974076231344f24e176c4622717d86ba906214b4bf83230b49c3f0f0841b25139a22f751f818033f5765)
(br 152
(k 7 10 0x15130fc8c099f8420aca02956a13f4506c26057520c053a82a1588674fd144ebaa0805934d8219d3f650f142329b22849188cba9b87e20c9864109f865e410c9846213fab02605930c848babb82ae1413fa10d)
(k 8 12 0xa8999483453f029061f8143d011d412217081a29040501f206ca1e0060a8c4fc05140544cfd0403653b01f999749b53a20e04067707c9065e20833204050454811d86507cbbc18ca18d081e880d61b8d4101a12b0120206c0504033120d25e49c159fc2c321dc83a20f900c0a1881fa1927790139988674ac2179ab0e4967704eee0989ce42741d100c0a0c93bc84e7909ddc654b07eba27412ba10d)))
(br 172
(br 97
(k 6 11 0x85ad6d3f0c83f13b684f2f72108c4311081621d539084627e6a8cab807e83fa8b01fa0feb699882199395802422289cc433262470c1381fa0fe99c995a116b492019321ab)
(br 115
(k 6 10 0x6d0ba0559168fc5f2e09c6e7f0b09dc4015fbf05f22720c1fd7b3f8b21988406ac0cc0506764193802ff7f26109fc39499427ef63757)
(k 8 13 0x4b8bf7e2fdc87ba15709e4cef2fcc49307f42ae2a49a0c1438df87141dfdc907264e920c8ba2709c04070189c5e5c0b003ef5a5d9bc2abe5d87612e37e56813c18b84e032e0389c3f011d47e27568b87e7104e7f5ada569c77e8400858035a2b49e0c5d0ec1c251d93b8dfdc81d426f7427204a7537a11910a030844ded727eae3484c250620eba01c26021efe0052c4a084040e261fc19d842348360e131fd0bd809074181ffcfe67423c41b3ff998621b7fbf01279341)))
(br 84
(br 152
(k 7 11 0xd50b4504cea820d64c7e19650459d1041f3263f7f00213418210c89a0906ea6a92fb68b3a24c7eca17fdaa3f4103eb34bc99aa723f45a17b06ace8ca09b832049f8839d589246731750de093f65b9)
(br 160
(k 7 10 0x2c8b441da8bf590070b0161c193a48d1975a9b63f02d077efe1f89c013a89cf4175d05c058085e5c1cac20ed4e40f1c8865d7e5a8231c323f6d0b40e83b50045a7bbfdf83607e0376d1079765)
(k 7 11 0x41298ca1e2707c8130288283279d0059d4501d04833540594411aa02839d27972b03e6520bd8410103a0c9c19482567e0088227d1d597a1027418308420994270297514ae7420ea8fe865c0964202832ca28b2074182883988840594270784f06590531b01074107cbf8974997fc19403456d142032f26fe2088445e32fd9cbf652db3)))
(br 68
(k 7 12 0x38807f4cbafd08455f32bf94207c96824904bf421040401a483881413bc1e89380087817d89faf70127417f9316aad0247f175a8fe0362025a2b200d0ba20e2b071010b7f310f403e4042d06689a22d07cb8801f115d693a0862751076a10afe2cb885a0c045941e193a481204d080741f8e8807831a95821712d06a021886c6b9a850041e80fbb350a0f97f65b9)
(k 7 11 0x6b6c453a8460990814ea1a72094ea6e0d1909c210d034672d3903466ccc731c8497250176203989c96a3231e5c721c928649c128865c0715c8ce432ca17cc41be38644b339cdabadc81a328380c7e13834017f5086a5e008028249014343f0189d14ae4c650048a3282ce8708284202ca03ec5e042a20f9d3f454fe80206d6d0ab92ea10af36a1b3d9ab)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch982 : ClosedState 0 238 (0x400000040004000000000000000000000000000, 0x10010491119511110410010400000000000000) :=
(br 128
(br 84
(br 103
(k 8 13 0x17ec279d5c95972ae02c14124e84a5107c8a225b9177f014122e4ac0f2e885fc0cb957b109c06d7c4a7b0b3356c02ea84a7b3f5c98bf85f2fd8275f01c4e05510144ef73a01f0c071709c0e1372561058a0f90867b2b9d024ea07b9578301f29d086965c8380e3614d720e62019720e42fe04c3627410388e4310e752c0490d2c432dadd2e0f72561c50c215301c6212cfc26690390ce8361450c841f20480cd20d8ac420f72ae02354fe620085ff2fd28fe625fb04a3d97fcbf4a3f98827348082e060c4562e0107d5b92f)
(br 95
(k 8 13 0x4194227588833b13972a17b317518a01ef5880a41ce843de50989d9de111780421b1470620f905d3f0295844af3a1a81421189494c35188855e85ec011d82e6fd285ec9d1441804233a0260c1d838881b690384c04bfa01c448303feae330900d88073b1a40ef662066130615808a51b18864493311274110251110ec312701005060051d5c029d8024e232a009081750ac87706114965)
(br 101
(k 7 10 0x254184a22368d400946e4ac1c2883806270285ea262ea5585f660a8c6a43509c445e4a8a04e222f00d98f652dc8867b012b41e0a146e4f706288049c1c03a0e8435108c5fc0f571792b282ed99a43327110cc515d09838313b0c4fc133d93c181207128563d97f42a2615856a119270141)
(k 7 12 0x86098020e820ed029607750a93b3f1ec1400819441d946500504411c9d8a230ee4041c9c3b2e41c4b0389662ea1c856574b54a284a5d0ba25b301fa5083fa664e221384c1c04dec13153f14c090887f49e0c03a48660990972362b1788e1399d0a99aaa1ad010961bb306c967e75038217b1357410b))))
(br 80
(k 7 12 0x3c44184e22821601683e2920970625a299427410b0160345208b8271fc184e0203491e22ed4804cc42190330b00f88647b2a8676c5f4209d0419858061c5f61b8a056139741c159381e0cb30388a08588a04e5602822e09e9420c18442d52022828717d808412b1068422329203fe13f8998ca40939a90662a90d46233551e2a1870cd048e02738f641a1190db7)
(br 86
(k 6 9 0x1f0e841c51041b43aa0f9941a558ed282fb5098820f88836e20bc8380b415901fd358145989d04cc2c441d074ca41a503a8642007fc5f64e161f413301bf)
(k 8 12 0x1e514098793f0493a0808c45c66b15044532f3a842c5889cdfa155a082779559bf428a2e556a1b7651f1e43289d8b72778545fd05ec4df2779e716cbf5651b5479dfa10d0260aedcf20483e51a4e8213988a109de514ca04f061a51c4e03e20ec8e039399d096607004664e228216284f28a07fc27336fa08f8f10ffe4e430be404598dffaa23b6fc684470de164e223c422823c404f1830893e6886272c95306116749bf))))
(br 84
(br 103
(k 7 9 0x16ad7915a86ae024092281bc812af62328b939ad02c369fd6bc80feb50cf62ff5701042bf5b87fc3f5fb297ece5a0d88c233906c627e114230500b6e5c9701db4ae7e05f20e0301f22a5739d52f)
(br 121
(k 6 9 0x225703866671b01cae11046fc050bc1c6d10ab9f80235566840157088c8b86e11e5c3b238c8880549108326e0e11e5c7e19571f01f0090cb83e21b6802427ebf2d)
(br 115
(k 7 12 0x339c888273fb382102a180a4fc72208e7be333ac81ff0108427192388812f1ed8fc8eae3e5f807d9bc8fc667390e4ae5a95d9c9d0c5b4a405b73f2d0fcae48872570d92865647f2b8084e0ec1f66f23918885817169aa3f2e1b46c1f313f2f)
(k 8 13 0x2e3fc6670583e5e2442e0e5908cb4058880259168f2237e1220e59a11681622720e40b226d1646cfc6ad0844649d2409c948e67110944e021288e723f2f07e92012d00e57089497e1fbf91d6ace1428e7201e522ab12115e224a0395cff8c0948e237e11d5ce4573fad9100e57178485e02238523b19111f0090aad41e84155abf8bc273d80e5d0cc9c64272e876291f2303c944409172360e230cc291b27010b41))))
(k 8 13 0x154026dc88060709cca328464fb622160aa164e653a9685a7184e0d23b3ab6440108db61a009682541228464e221672125d40105a285aca0082167014bb4a161a7e0b8340706833411044a4e2216320bf220605813c884eabe2920e1f9948a2f82d040404f7217f80417dbf8334282162195a3f85a0916444408858168a00b296df80b068165a660ca410b0731035a088928164403b281e8a2848e62910d3f122174442d04030384524014048e5d2f0a47605110146d3f0a4760511a10d19b7)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed6 : ClosedState 0 238 (0x400000040004000000000000000000000000000, 0x10010491118410010000000000000000000000) :=
(br 76
(br 128
(br 103
branch689
(br 109
branch698
branch706))
(br 108
(br 121
branch719
branch726)
(br 104
branch741
branch759)))
(br 82
(br 108
(br 133
branch772
branch779)
(br 92
branch794
(br 128
(br 84
branch803
branch809)
branch825)))
(br 64
(br 108
branch831
(br 128
branch849
(br 104
branch859
branch866)))
(br 58
(br 108
branch883
(br 104
branch896
(br 96
branch912
branch925)))
(br 108
branch931
(br 92
branch946
(br 104
branch960
(br 96
branch971
branch982))))))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,true)],
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,true),(97,false),(101,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,true),(148,true),(97,false),(117,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,true),(148,true),(97,false),(117,false),(107,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,true),(133,true),(148,true),(97,false),(117,false),(107,false),(122,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, false), (101, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, false), (122, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, false), (88, true)]) closed5 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, false), (88, false), (154, true)]) closed6 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := OMA.Board238.result
