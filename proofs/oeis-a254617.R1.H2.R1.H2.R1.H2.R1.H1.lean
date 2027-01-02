import OMAReductions.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254617.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254617.R1.H2.R1.H2.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A254617 and https://oeis.org/A254574 by Zhi-Wei Sun
-- Credit: @JeremyDevs for the original Lean definition.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d30f9bb22ec90a6aede6268dc9bffc808cb36f30/proofs/oeis-a254617.R1.H2.R1.H1.R1.H1.lean
-- Credit: @mattdax
-- Adapted from the preceding even range. Two different witnesses are now
-- located immediately above the quadratic main term, within a linear window.
-- Upstream code copyright 2026 Guillaume Baud and the Left to Solve contributors,
-- Apache License 2.0. The certificate uses a 31-bit radix, longer input lists,
-- new tables and a paired lookup theorem. All numeric checks run in the kernel.

-- Credit: @lastguru-net for the packed generating function and sparse digit lemmas
-- from the accepted proof of A254617.R2.H1 via the LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230270
-- This certificate uses smaller bounds and an independent parity-specific table.

namespace PentagonalBounds

open Finset

private abbrev width := 31
private abbrev radix := 2 ^ width
private abbrev limit := 354000

private def tri (i : ℕ) := i * (i + 1) / 2
private def pentPlus (i : ℕ) := i * (3 * i + 1) / 2
private def pentMinus (i : ℕ) := i * (3 * i - 1) / 2

-- A balanced dyadic tree evaluates the sparse base-2^31 polynomial.
private def pack (pos digit : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => digit i
  | k + 1 =>
    let j := i + 2 ^ k
    pack pos digit i k + (pack pos digit j k <<< (width * (pos j - pos i)))

private def encode (pos digit : ℕ → ℕ) (k : ℕ) : ℕ :=
  pack pos digit 0 k <<< (width * pos 0)

private def input (pos : ℕ → ℕ) : ℕ := encode pos (fun i => if pos i ≤ limit then 1 else 0) 10

private def product : ℕ := input tri * input pentPlus * input pentMinus
private theorem shift_eq (a n : ℕ) : a <<< (width * n) = a * radix ^ n := by
  rw [Nat.shiftLeft_eq, pow_mul]

private theorem pack_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (i k : ℕ) :
    pack f d i k = ∑ j ∈ range (2 ^ k), d (i + j) * radix ^ (f (i + j) - f i) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack, ih, shift_eq]
    rw [pow_succ, Nat.mul_two, sum_range_add, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc, ← pow_add]
    simp only [← Nat.add_assoc]
    congr 2
    have hb := h (Nat.le_add_right i (2 ^ k))
    have hc := h (Nat.le_add_right (i + 2 ^ k) j)
    omega

private theorem encode_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (k : ℕ) :
    encode f d k = ∑ i ∈ range (2 ^ k), d i * radix ^ f i := by
  rw [encode, shift_eq, pack_eq h, sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [zero_add, mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel (h (Nat.zero_le i))]

private def crop (f : ℕ → ℕ) : Finset ℕ := (range (2 ^ 10)).filter (fun i => f i ≤ limit)

private theorem input_eq {f : ℕ → ℕ} (h : Monotone f) :
    input f = ∑ i ∈ crop f, radix ^ f i := by
  rw [input, encode_eq h, crop, sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

private theorem monoTri : Monotone tri := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoPlus : Monotone pentPlus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoMinus : Monotone pentMinus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private def triples : Finset (ℕ × ℕ × ℕ) := crop tri ×ˢ (crop pentPlus ×ˢ crop pentMinus)

private def exponent (p : ℕ × ℕ × ℕ) := tri p.1 + pentPlus p.2.1 + pentMinus p.2.2

private theorem mul_three_sums (s t u : Finset ℕ) (f g h : ℕ → ℕ) :
    ((∑ i ∈ s, radix ^ f i) * (∑ i ∈ t, radix ^ g i)) * (∑ i ∈ u, radix ^ h i) =
      ∑ p ∈ s ×ˢ (t ×ˢ u), radix ^ (f p.1 + g p.2.1 + h p.2.2) := by
  rw [sum_mul]
  simp only [sum_product, sum_mul, mul_assoc]
  apply sum_congr rfl
  intro i hi
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  simp only [← pow_add, Nat.add_assoc]

private theorem product_eq : product = ∑ p ∈ triples, radix ^ exponent p :=
  (congrArg₂ (· * ·) (congrArg₂ (· * ·) (input_eq monoTri) (input_eq monoPlus))
    (input_eq monoMinus)).trans (mul_three_sums _ _ _ tri pentPlus pentMinus)

private theorem small_crop (f : ℕ → ℕ) : (crop f).card ≤ 2 ^ 10 := by
  simpa only [crop, card_range] using card_filter_le (s := range (2 ^ 10)) (p := fun i => f i ≤ limit)

private theorem small_triples : triples.card < radix :=
  ((card_product (crop tri) (crop pentPlus ×ˢ crop pentMinus)).trans
    (congrArg ((crop tri).card * ·) (card_product (crop pentPlus) (crop pentMinus)))).trans_lt
    ((Nat.mul_le_mul (small_crop tri)
      (Nat.mul_le_mul (small_crop pentPlus) (small_crop pentMinus))).trans_lt (by decide))

private def read (a k : ℕ) : ℕ := a / radix ^ k % radix

private theorem read_land (a b k : ℕ) : read (a &&& b) k = read a k &&& read b k := by
  simp only [read, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem read_parts {lo mid hi k : ℕ} (hl : lo < radix ^ k) (hm : mid < radix) :
    read (lo + radix ^ k * (mid + radix * hi)) k = mid := by
  rw [read, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem read_sum {α : Type*} (s : Finset α) (f d : α → ℕ) (k : ℕ)
    (hl : (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) < radix ^ k)
    (hm : (∑ i ∈ s.filter (fun i => f i = k), d i) < radix) :
    read (∑ i ∈ s, d i * radix ^ f i) k = ∑ i ∈ s.filter (fun i => f i = k), d i := by
  let hi := ∑ i ∈ s.filter (fun i => k < f i), d i * radix ^ (f i - (k + 1))
  have he : (∑ i ∈ s, d i * radix ^ f i) =
      (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) + radix ^ k *
        ((∑ i ∈ s.filter (fun i => f i = k), d i) + radix * hi) := by
    dsimp only [hi]
    simp only [sum_filter, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rcases lt_trichotomy (f i) k with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h, mul_comm]
    · simp only [h, h.ne', not_lt_of_ge h.le, if_false, if_true, mul_zero, zero_add]
      rw [← mul_assoc (radix ^ k), ← pow_succ]
      calc
        d i * radix ^ f i = d i * radix ^ ((k + 1) + (f i - (k + 1))) :=
          congrArg (fun e => d i * radix ^ e) (Nat.add_sub_of_le h).symm
        _ = _ := by rw [pow_add]; ac_rfl
  rw [he]
  exact read_parts hl hm

private theorem read_simple {α : Type*} (s : Finset α) (f : α → ℕ) (hcard : s.card < radix)
    (m : ℕ) : read (∑ i ∈ s, radix ^ f i) m = (s.filter (fun p => f p = m)).card := by
  have hm : (∑ i ∈ s.filter (fun i => f i = m), 1) < radix := by
    simpa using (card_filter_le _ _).trans_lt hcard
  have hlo : (∑ i ∈ s.filter (fun i => f i < m), 1 * radix ^ f i) < radix ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      let low := s.filter (fun i => f i < k + 1)
      have hb : ∀ i ∈ low, 1 * radix ^ f i ≤ radix ^ k := by
        intro i hi
        rw [one_mul]
        have hh : f i < k + 1 := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right (by decide : 0 < radix) (Nat.le_of_lt_succ hh)
      calc
        _ ≤ ∑ _ ∈ low, radix ^ k := sum_le_sum hb
        _ = low.card * radix ^ k := by simp
        _ < radix ^ (k + 1) := by
          rw [pow_succ, mul_comm (radix ^ k)]
          exact Nat.mul_lt_mul_of_pos_right ((card_filter_le _ _).trans_lt hcard) (by positivity)
  simpa using read_sum s f (fun _ => 1) m hlo hm

private theorem read_product (m : ℕ) :
    read product m = (triples.filter (fun p => exponent p = m)).card :=
  (congrArg (fun z => read z m) product_eq).trans (read_simple triples exponent small_triples m)

private def positions0 : Array ℕ := #[
  85408, 85807, 86743, 87432, 87852, 88173, 88983, 89533, 89753, 89867, 89893, 90712, 91043, 91482, 91813, 92177,
  92437, 93122, 93305, 93507, 94837, 95278, 95307, 96202, 96357, 97488, 97530, 99353, 99457, 101338, 101723, 101872,
  101922, 102572, 102612, 103118, 103133, 103742, 104068, 104848, 105498, 105762, 106737, 107543, 107603, 107773, 107878, 107955
]

private def positions1 : Array ℕ := #[
  108037, 108912, 109502, 109957, 111343, 111372, 111768, 113077, 113367, 113857, 114143, 114417, 114638, 115352, 116003, 116068,
  116208, 116223, 116608, 117158, 117553, 118168, 118302, 119433, 119863, 119962, 120192, 120352, 120798, 123098, 123108, 123657,
  124048, 125505, 125617, 126198, 126757, 126793, 126897, 126947, 127177, 128477, 128792, 129177, 129837, 129907, 130857, 131077
]

private def positions2 : Array ℕ := #[
  131447, 131553, 132117, 132932, 133092, 133387, 133433, 133722, 133898, 134072, 135207, 135792, 135913, 137677, 138223, 138487,
  139532, 139558, 139673, 139883, 140323, 140793, 141598, 144348, 144558, 146383, 146582, 148462, 148493, 149353, 149652, 150047,
  150712, 151628, 152622, 153357, 153498, 153918, 154048, 154573, 154793, 154888, 155227, 155458, 156648, 157207, 157548, 157788
]

private def positions3 : Array ℕ := #[
  158668, 158913, 158923, 158978, 159053, 159603, 159657, 159672, 160327, 160553, 160782, 162108, 163703, 163808, 164522, 165257,
  166277, 167938, 168653, 169198, 170187, 170277, 172213, 172283, 172993, 173643, 174103, 174292, 175093, 175412, 175568, 175652,
  175883, 176128, 176567, 176738, 177232, 177438, 178102, 178933, 179103, 179180, 180693, 181292, 181418, 181903, 183805, 183847
]

private def positions4 : Array ℕ := #[
  185277, 186773, 186787, 188173, 188602, 189008, 189778, 190843, 192732, 193278, 193762, 194055, 194378, 194442, 194627, 194833,
  195817, 196057, 197227, 198452, 198612, 199228, 199733, 200437, 200542, 200593, 200930, 201055, 201403, 202803, 203457, 203842,
  204868, 205778, 206278, 206312, 206438, 207237, 209498, 210433, 212253, 212603, 212977, 215608, 215707, 215788, 215802, 215867
]

private def positions5 : Array ℕ := #[
  215893, 216077, 216882, 217793, 218287, 219288, 219330, 220172, 221783, 222042, 222438, 223572, 224577, 225002, 225717, 225892,
  226773, 226883, 226978, 227257, 228005, 228738, 229048, 229868, 232128, 232898, 233962, 233988, 234730, 235698, 235733, 235902,
  236123, 236767, 237278, 237287, 237733, 237813, 238708, 241872, 242402, 243207, 243713, 244138, 244362, 247680, 249927, 250202
]

private def positions6 : Array ℕ := #[
  251005, 251057, 252253, 252632, 252667, 254855, 254942, 255383, 256098, 256458, 257118, 257203, 257830, 258782, 261368, 261892,
  262082, 262208, 262642, 263612, 263643, 264193, 264657, 264903, 265302, 265687, 266358, 270012, 270342, 270377, 270747, 272313,
  273587, 273743, 275078, 275953, 276513, 276667, 276788, 276838, 276943, 277593, 277853, 279243, 280083, 280177, 280307, 282052
]

private def positions7 : Array ℕ := #[
  284087, 285567, 285578, 285643, 285907, 288542, 289018, 289092, 289708, 290228, 292938, 293308, 293873, 294617, 294652, 295868,
  296242, 296403, 297403, 297688, 298052, 299405, 299613, 299718, 300187, 302248, 304627, 304662, 305542, 306027, 306153, 306193,
  306417, 307217, 307880, 308237, 308408, 309513, 310080, 310753, 310768, 311627, 313242, 314663, 316273, 316752, 318313, 319738
]

private def positions8 : Array ℕ := #[
  320882, 320888, 321427, 321883, 323247, 325102, 325898, 327867, 332732, 333598, 337378, 338823, 342357, 343163, 344303, 353030
]

private def positions : Array (Array ℕ) := #[
  positions0, positions1, positions2, positions3, positions4, positions5, positions6, positions7, positions8
]

private def counts0 : Array ℕ := #[
  405, 403, 415, 407, 417, 409, 411, 407, 403, 421, 411, 413, 409, 413, 405, 401,
  415, 431, 401, 419, 423, 417, 427, 431, 427, 429, 439, 423, 429, 425, 435, 421,
  451, 447, 425, 449, 419, 445, 451, 435, 455, 445, 439, 461, 461, 457, 449, 433
]

private def counts1 : Array ℕ := #[
  453, 453, 433, 443, 465, 447, 437, 459, 443, 437, 471, 475, 473, 441, 441, 477,
  481, 469, 477, 455, 479, 467, 459, 469, 471, 457, 463, 463, 473, 465, 479, 467,
  495, 481, 495, 483, 485, 497, 501, 475, 503, 485, 499, 489, 483, 501, 497, 499
]

private def counts2 : Array ℕ := #[
  511, 487, 493, 493, 487, 513, 513, 515, 489, 517, 491, 511, 515, 491, 525, 519,
  505, 505, 503, 517, 527, 525, 523, 537, 507, 507, 537, 521, 519, 529, 529, 533,
  531, 523, 543, 521, 527, 545, 551, 533, 551, 535, 557, 553, 541, 549, 543, 553
]

private def counts3 : Array ℕ := #[
  545, 539, 555, 547, 555, 531, 563, 535, 539, 547, 541, 559, 563, 509, 509, 561,
  557, 573, 577, 565, 561, 575, 559, 571, 549, 571, 575, 585, 591, 565, 573, 577,
  569, 567, 587, 579, 589, 579, 583, 587, 581, 589, 569, 567, 597, 585, 603, 583
]

private def counts4 : Array ℕ := #[
  607, 603, 591, 611, 599, 581, 613, 605, 609, 615, 609, 601, 615, 607, 621, 611,
  617, 623, 597, 593, 605, 619, 599, 621, 617, 601, 625, 593, 619, 627, 627, 613,
  595, 637, 625, 629, 623, 595, 629, 647, 639, 639, 635, 641, 635, 645, 633, 645
]

private def counts5 : Array ℕ := #[
  641, 643, 643, 633, 647, 631, 649, 663, 651, 657, 637, 655, 653, 649, 653, 651,
  665, 631, 671, 673, 659, 663, 673, 657, 671, 655, 667, 677, 659, 675, 661, 665,
  667, 685, 677, 661, 681, 679, 675, 691, 679, 697, 669, 691, 695, 683, 689, 707
]

private def counts6 : Array ℕ := #[
  701, 705, 707, 685, 683, 695, 693, 681, 709, 715, 713, 703, 697, 717, 687, 717,
  711, 701, 715, 711, 709, 705, 727, 721, 699, 669, 693, 713, 725, 687, 733, 721,
  733, 689, 731, 729, 699, 731, 703, 741, 737, 737, 727, 725, 741, 735, 719, 747
]

private def counts7 : Array ℕ := #[
  729, 723, 751, 735, 739, 745, 745, 755, 749, 747, 757, 739, 719, 751, 763, 723,
  753, 763, 771, 753, 761, 769, 743, 749, 769, 767, 777, 767, 777, 779, 771, 757,
  761, 765, 781, 765, 775, 743, 775, 773, 755, 783, 759, 785, 791, 773, 759, 797
]

private def counts8 : Array ℕ := #[
  799, 799, 791, 793, 793, 783, 781, 789, 787, 795, 779, 789, 795, 785, 797, 787
]

private def counts : Array (Array ℕ) := #[
  counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8
]

private def seek0 : Array ℕ := #[
  15, 18, 1, 8, 0, 14, 3, 7, 5, 12, 6, 10, 11, 13, 2, 16,
  4, 21, 19, 36, 9, 31, 20, 27, 29, 34, 22, 24, 25, 28, 17, 23,
  47, 50, 30, 39, 54, 57, 26, 42, 61, 62, 51, 56, 37, 41, 33, 53
]

private def seek1 : Array ℕ := #[
  35, 46, 32, 38, 48, 49, 40, 67, 45, 73, 55, 70, 43, 44, 74, 75,
  52, 77, 69, 79, 65, 71, 58, 72, 60, 76, 59, 87, 63, 66, 68, 78,
  64, 81, 83, 92, 84, 89, 97, 100, 91, 104, 106, 109, 98, 99, 80, 82
]

private def seek2 : Array ℕ := #[
  85, 94, 90, 95, 86, 93, 88, 114, 112, 113, 120, 121, 157, 158, 96, 107,
  101, 102, 103, 108, 105, 115, 111, 124, 123, 131, 118, 129, 110, 117, 116, 132,
  125, 126, 128, 149, 127, 135, 137, 151, 119, 122, 145, 152, 140, 154, 130, 142
]

private def seek3 : Array ℕ := #[
  133, 144, 147, 153, 141, 168, 134, 136, 139, 143, 146, 148, 138, 160, 155, 166,
  159, 164, 150, 156, 163, 173, 177, 187, 176, 186, 167, 169, 161, 174, 165, 170,
  162, 175, 179, 181, 184, 197, 182, 191, 171, 189, 178, 183, 180, 185, 172, 194
]

private def seek4 : Array ℕ := #[
  211, 219, 224, 229, 188, 210, 196, 214, 203, 217, 190, 193, 199, 212, 192, 205,
  200, 202, 195, 207, 198, 223, 201, 204, 208, 216, 213, 220, 206, 215, 209, 228,
  218, 226, 221, 222, 227, 230, 245, 257, 238, 243, 234, 236, 225, 250, 232, 233
]

private def seek5 : Array ℕ := #[
  235, 240, 241, 242, 237, 239, 231, 244, 246, 253, 248, 255, 252, 254, 251, 265,
  249, 263, 260, 268, 270, 275, 247, 261, 256, 271, 266, 272, 282, 313, 258, 264,
  259, 262, 269, 278, 267, 274, 277, 280, 276, 295, 285, 292, 273, 291, 302, 317
]

private def seek6 : Array ℕ := #[
  286, 321, 279, 283, 294, 314, 284, 293, 281, 300, 312, 324, 288, 305, 299, 326,
  289, 309, 287, 290, 296, 308, 304, 307, 298, 315, 297, 306, 301, 303, 334, 348,
  311, 319, 337, 351, 316, 331, 310, 330, 323, 336, 322, 325, 318, 320, 333, 339
]

private def seek7 : Array ℕ := #[
  328, 329, 340, 347, 327, 332, 358, 373, 341, 342, 335, 345, 344, 359, 338, 349,
  352, 355, 343, 376, 346, 367, 378, 382, 356, 368, 350, 353, 369, 371, 361, 363,
  357, 360, 354, 366, 375, 381, 372, 374, 362, 364, 365, 394, 370, 390, 377, 389
]

private def seek8 : Array ℕ := #[
  379, 397, 392, 399, 391, 395, 380, 386, 387, 388, 393, 396, 383, 398, 384, 385
]

private def seek : Array (Array ℕ) := #[
  seek0, seek1, seek2, seek3, seek4, seek5, seek6, seek7, seek8
]

private def entries := 400
private def get (xs : Array (Array ℕ)) (i fallback : ℕ) : ℕ :=
  (xs.getD (i / 48) #[]).getD (i % 48) fallback
private def pos (i : ℕ) : ℕ := if i < entries then get positions i limit else limit
private def digit (i : ℕ) : ℕ := if i < entries then get counts i 0 else 0
private def maskDigit (i : ℕ) : ℕ := if i < entries then radix - 1 else 0
private def locate (i : ℕ) : ℕ := get seek i 0
private def mask : ℕ := encode pos maskDigit 9
private def expected : ℕ := encode pos digit 9

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem certified : product &&& mask = expected := by decide +kernel

private def valid (i : ℕ) : Bool := decide
  (0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = 2 * (i / 2) + 401 ∧ (i + 1 < entries → pos i < pos (i + 1)))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem valid_table : (List.range entries).all valid = true := by
  decide +kernel

private theorem data_ok {i : ℕ} (hi : i < entries) :
    0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = 2 * (i / 2) + 401 ∧ (i + 1 < entries → pos i < pos (i + 1)) :=
  of_decide_eq_true (List.all_eq_true.mp valid_table i (List.mem_range.mpr hi))


private def window (i : ℕ) : Bool :=
  let n := 2 * i + 401
  decide (n^2 < 2 * pos (locate (2*i)) ∧ pos (locate (2*i)) < pos (locate (2*i+1)) ∧
    2 * pos (locate (2*i+1)) ≤ n^2 + 138*n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem windows : (List.range 200).all window = true := by decide +kernel

private theorem strict_positions {i j : ℕ} (hij : i < j) (hj : j < entries) : pos i < pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (data_ok (i := j) (by omega)).2.2.2.2.2 hj
    by_cases h : i = j
    · simpa [h] using hstep
    · exact (ih (by omega) (by omega)).trans hstep

private theorem mono_pos : Monotone pos := by
  intro i j h
  by_cases hj : j < entries
  · rcases h.lt_or_eq with he | rfl
    · exact (strict_positions he hj).le
    · rfl
  · rw [show pos j = limit from if_neg hj]
    by_cases hi : i < entries
    · exact (data_ok hi).2.1.le
    · rw [show pos i = limit from if_neg hi]

private theorem geometric (k : ℕ) : (∑ j ∈ range k, (radix - 1) * radix ^ j) < radix ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < radix ^ k + (radix - 1) * radix ^ k := Nat.add_lt_add_right ih _
      _ = 1 * radix ^ k + (radix - 1) * radix ^ k :=
        congrArg (· + (radix - 1) * radix ^ k) (one_mul _).symm
      _ = _ := by
        rw [← add_mul, show 1 + (radix - 1) = radix by decide, mul_comm]

private theorem sparse_read (d : ℕ → ℕ) (hz : ∀ i, entries ≤ i → d i = 0)
    (hb : ∀ i < entries, d i < radix) {i : ℕ} (hi : i < entries) :
    read (encode pos d 9) (pos i) = d i := by
  rw [encode_eq mono_pos]
  have he : (∑ j ∈ range (2 ^ 9), d j * radix ^ pos j) = ∑ j ∈ range entries, d j * radix ^ pos j := by
    rw [show range entries = (range (2 ^ 9)).filter (· < entries) by
      ext j
      simp only [mem_range, mem_filter]
      constructor
      · intro h; exact ⟨h.trans (by decide),h⟩
      · exact And.right]
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    split_ifs with h
    · rfl
    · simp [hz j (by omega)]
  rw [he]
  let low := (range entries).filter (fun j => pos j < pos i)
  have hinj : Set.InjOn pos (range entries : Set ℕ) := by
    intro j hj k hk heq
    have hj' := mem_range.mp (mem_coe.mp hj)
    have hk' := mem_range.mp (mem_coe.mp hk)
    rcases lt_trichotomy j k with h | h | h
    · exact ((strict_positions h hk').ne heq).elim
    · exact h
    · exact ((strict_positions h hj').ne' heq).elim
  have hmid : (range entries).filter (fun j => pos j = pos i) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton, mem_range]
    constructor
    · rintro ⟨h,heq⟩
      exact hinj (by simpa using h) (by simpa using hi) heq
    · rintro rfl; exact ⟨hi,rfl⟩
  have hlo : (∑ j ∈ low, d j * radix ^ pos j) < radix ^ pos i := calc
    _ ≤ ∑ j ∈ low, (radix - 1) * radix ^ pos j := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right _ (by have := hb j (mem_range.mp (mem_filter.mp hj).1); omega)
    _ = ∑ k ∈ low.image pos, (radix - 1) * radix ^ k := by
      rw [sum_image]
      intro j hj k hk hk'
      exact hinj (mem_coe.mpr (mem_filter.mp hj).1) (mem_coe.mpr (mem_filter.mp hk).1) hk'
    _ ≤ ∑ j ∈ range (pos i), (radix - 1) * radix ^ j := by
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hk).2
    _ < _ := geometric _
  rw [read_sum (range entries) pos d (pos i) hlo (by rw [hmid,sum_singleton]; exact hb i hi),
    hmid, sum_singleton]

private theorem decoded {i : ℕ} (hi : i < entries) : read product (pos i) = digit i := by
  have hm : read mask (pos i) = radix - 1 :=
    (sparse_read maskDigit (fun j h => if_neg (by omega))
      (fun j h => by rw [maskDigit, if_pos h]; decide) hi).trans (if_pos hi)
  have hv : read expected (pos i) = digit i :=
    sparse_read digit (fun j h => if_neg (by omega)) (fun j h => (data_ok h).2.2.1) hi
  calc
    read product (pos i) = read product (pos i) % radix := (Nat.mod_mod _ _).symm
    _ = read product (pos i) &&& (radix - 1) := (Nat.and_two_pow_sub_one_eq_mod _ _).symm
    _ = read product (pos i) &&& read mask (pos i) := congrArg (read product (pos i) &&& ·) hm.symm
    _ = read (product &&& mask) (pos i) := (read_land _ _ _).symm
    _ = read expected (pos i) := congrArg (fun z => read z (pos i)) certified
    _ = digit i := hv

open OMA.S_oeis_a254617

private theorem index_le_tri (i : ℕ) : i ≤ tri i := by
  by_cases hi : i = 0
  · simp [hi, tri]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem index_le_plus (i : ℕ) : i ≤ pentPlus i := by
  by_cases hi : i = 0
  · simp [hi, pentPlus]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem index_le_minus (i : ℕ) : i ≤ pentMinus i := by
  by_cases hi : i = 0
  · simp [hi, pentMinus]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem crop_mem {f : ℕ → ℕ} (hm : Monotone f) (hlarge : limit < f (2 ^ 10))
    {i m : ℕ} (h : f i ≤ m) (hm' : m ≤ limit) : i ∈ crop f := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, h.trans hm'⟩
  by_contra! hbig
  exact (hlarge.trans_le (hm hbig)).not_ge (h.trans hm')

private theorem r_eq_read (m : ℕ) (hm : m ≤ limit) : r m = read product m := by
  refine (congrArg Finset.card (show
    ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter (fun p => exponent p = m)) =
      triples.filter (fun p => exponent p = m) from ?_)).trans (read_product m).symm
  ext p
  simp only [mem_filter, mem_product, mem_range, triples]
  constructor
  · rintro ⟨_,h⟩
    have ht : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := h
    exact ⟨⟨crop_mem monoTri (by decide) (by omega) hm,
      crop_mem monoPlus (by decide) (by omega) hm,
      crop_mem monoMinus (by decide) (by omega) hm⟩,h⟩
  · rintro ⟨_,h⟩
    have ht : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := h
    exact ⟨⟨by have := index_le_tri p.1; omega, by have := index_le_plus p.2.1; omega,
      by have := index_le_minus p.2.2; omega⟩,h⟩


private theorem value_at (i : ℕ) (hi : i < entries) :
    r (pos (locate i)) = 2 * (i / 2) + 401 := by
  have h := data_ok hi
  have hl := h.2.2.2.1
  rw [r_eq_read _ (data_ok hl).2.1.le, decoded hl]
  exact h.2.2.2.2.1

theorem two_above (n : ℕ) (hn : 400 < n) (hn' : n ≤ 800) (hp : Odd n) :
    ∃ u v : ℕ, n^2 < 2*u ∧ u < v ∧ 2*v ≤ n^2 + 138*n ∧ r u = n ∧ r v = n := by
  obtain ⟨q,hq⟩ := hp
  let i := (n - 401) / 2
  have hi : i < 200 := by dsimp [i]; omega
  have en : 2 * i + 401 = n := by dsimp [i]; omega
  have hw : (2 * i + 401)^2 < 2 * pos (locate (2*i)) ∧ pos (locate (2*i)) < pos (locate (2*i+1)) ∧
      2 * pos (locate (2*i+1)) ≤ (2 * i + 401)^2 + 138*(2 * i + 401) :=
    of_decide_eq_true (List.all_eq_true.mp windows i (List.mem_range.mpr hi))
  rw [en] at hw
  refine ⟨_, _, hw.1, hw.2.1, hw.2.2, ?_, ?_⟩
  · rw [value_at _ (by unfold entries; omega)]
    omega
  · rw [value_at _ (by unfold entries; omega)]
    omega

end PentagonalBounds


-- Credit for r_eq_ternary, ternary_auto_invariants and the final filter equality
-- goes to @science-prince for the merged parent reduction A254617.R1.H2.R1 via the LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/347737
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a254617.R1.H2.R1.lean
namespace TernaryChange

open OMA.S_oeis_a254617

private lemma two_dvd_tri (x : ℕ) : 2 ∣ x * (x + 1) :=
  (Nat.even_mul_succ_self x).two_dvd

private lemma two_dvd_pent_pos (y : ℕ) : 2 ∣ y * (3 * y + 1) := by
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_dvd_pent_neg (z : ℕ) : 2 ∣ z * (3 * z - 1) := by
  cases z with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have h : 3 * (k + k + 1) - 1 = 6 * k + 2 := by omega
      rw [h]; ring
    · refine ⟨(k + 1) * (6 * k + 5), ?_⟩
      have h : 3 * (2 * k + 1 + 1) - 1 = 6 * k + 5 := by omega
      rw [h]; ring

private lemma ternary_auto_invariants {m a b c : ℕ}
    (h : 3 * a ^ 2 + b ^ 2 + c ^ 2 = 24 * m + 5) (ha : a % 2 = 1) :
    b % 2 = 1 ∧ c % 2 = 1 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 := by
  have hsq4 : ∀ n : ℕ, n % 2 = 0 → n ^ 2 % 4 = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have hsq4_odd : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hn
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have ha4 : a ^ 2 % 4 = 1 := hsq4_odd a ha
  have hb2 : b % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
      · have := hsq4 b hb0; have := hsq4 c hc0; omega
      · have := hsq4 b hb0; have := hsq4_odd c hc1; omega
    · exact hb1
  have hc2 : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · have := hsq4_odd b hb2
      have := hsq4 c hc0
      omega
    · exact hc1
  have hsq3 : ∀ n : ℕ, n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    intro n
    rw [pow_two, Nat.mul_mod]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    match n % 3, hlt with
    | 0, _ => left; decide
    | 1, _ => right; decide
    | 2, _ => right; decide
  have hb3 : b % 3 ≠ 0 := by
    intro h0
    have h1 : b ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 c with hc | hc <;> omega
  have hc3 : c % 3 ≠ 0 := by
    intro h0
    have h1 : c ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 b with hb | hb <;> omega
  exact ⟨hb2, hc2, hb3, hc3⟩

private lemma r_eq_ternary (m : ℕ) :
    r m =
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card := by
  unfold r
  apply Finset.card_bij
    (fun p _ => (2 * p.1 + 1, 6 * p.2.1 + 1, if p.2.2 = 0 then 1 else 6 * p.2.2 - 1))
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨_, _, _⟩, heq⟩ := hp
    have hmul :
        24 * (x * (x + 1) / 2) + 24 * (y * (3 * y + 1) / 2) +
          24 * (z * (3 * z - 1) / 2) = 24 * m := by omega
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    rw [hx_id, hy_id, hz_id] at hmul
    have hsum :
        3 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 +
          (if z = 0 then 1 else 6 * z - 1) ^ 2 = 24 * m + 5 := by
      cases z with
      | zero =>
        simp only [↓reduceIte, zero_mul, mul_zero, add_zero] at hmul ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hmul ⊢
        linarith
    refine ⟨⟨?_, ?_, ?_⟩, hsum, by omega, by omega, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · cases z with
      | zero => right; rfl
      | succ n =>
        left
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        omega
  · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx, hy, hz⟩ := heq
    have hx' : x1 = x2 := by omega
    have hy' : y1 = y2 := by omega
    have hz' : z1 = z2 := by
      cases z1 <;> cases z2 <;> simp at hz <;> omega
    exact Prod.ext hx' (Prod.ext hy' hz')
  · intro ⟨a, b, c⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨_, hsum, ha, hb, hc⟩ := hq
    let x := a / 2
    let y := b / 6
    let z := if c = 1 then 0 else (c + 1) / 6
    have hax : 2 * x + 1 = a := by omega
    have hby : 6 * y + 1 = b := by omega
    have hcz : (if z = 0 then 1 else 6 * z - 1) = c := by
      rcases hc with hc5 | hc1
      · have hne : c ≠ 1 := by omega
        have hz_eq : z = (c + 1) / 6 := by dsimp [z]; rw [if_neg hne]
        have hz_pos : z ≠ 0 := by rw [hz_eq]; omega
        rw [if_neg hz_pos, hz_eq]
        omega
      · subst hc1
        simp [z]
    have hmul : 12 * (x * (x + 1)) + 12 * (y * (3 * y + 1)) + 12 * (z * (3 * z - 1)) = 24 * m := by
      rw [← hax, ← hby, ← hcz] at hsum
      cases hz0 : z with
      | zero =>
        simp only [hz0, ↓reduceIte, zero_mul, mul_zero, add_zero] at hsum ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [hz0, Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hsum ⊢
        linarith
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    have htri : x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m := by
      omega
    have hxm : x ≤ m := by
      have : x * (x + 1) / 2 ≤ m := by omega
      have : x * (x + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_tri x
        omega
      nlinarith
    have hym : y ≤ m := by
      have : y * (3 * y + 1) / 2 ≤ m := by omega
      have : y * (3 * y + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_pent_pos y
        omega
      nlinarith
    have hzm : z ≤ m := by
      have : z * (3 * z - 1) / 2 ≤ m := by omega
      cases hz0 : z with
      | zero => omega
      | succ n =>
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        have hle : (n + 1) * (3 * n + 2) ≤ 2 * m := by
          obtain ⟨k, hk⟩ := two_dvd_pent_neg (n + 1)
          rw [hz0, hsn] at this
          rw [hsn] at hk
          omega
        nlinarith only [hle]
    refine ⟨(x, y, z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, htri⟩
    · exact Prod.ext hax (Prod.ext hby hcz)

private lemma filtered_eq : ∀ m : ℕ,
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = r m := by
    intro m
    rw [r_eq_ternary m]
    congr 1
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hmem, hsum, ha, _, _, _, _, hb6, hc6⟩
      exact ⟨hmem, hsum, ha, hb6, hc6⟩
    · rintro ⟨hmem, hsum, ha, hb6, hc6⟩
      obtain ⟨hb2, hc2, hb3, hc3⟩ := ternary_auto_invariants hsum ha
      exact ⟨hmem, hsum, ha, hb2, hc2, hb3, hc3, hb6, hc6⟩

end TernaryChange

open OMA.S_oeis_a254617 PentagonalBounds TernaryChange

theorem OMA.solution : OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' hp
  obtain ⟨u, v, _, huv, _, _, hv⟩ := two_above n hn hn' hp
  exact ⟨v, by omega, (filtered_eq v).trans hv⟩
