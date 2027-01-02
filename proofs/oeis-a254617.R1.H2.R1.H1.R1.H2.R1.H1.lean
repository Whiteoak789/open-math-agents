import OMAReductions.R_oeis_a254617_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a254617.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254617.R1.H2.R1.H1.R1.H2.R1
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
  84517, 86830, 87368, 88118, 88598, 88677, 89833, 90218, 90322, 91583, 92077, 92198, 92472, 92913, 93277, 94123,
  94222, 94397, 95213, 95462, 95528, 95972, 96042, 96333, 96672, 96763, 97763, 98062, 98352, 98863, 99205, 99283,
  99492, 100533, 100687, 100988, 102273, 102418, 103832, 104287, 104453, 104693, 104728, 104782, 104908, 105758, 106653, 107122
]

private def positions1 : Array ℕ := #[
  107487, 107907, 108002, 108072, 108082, 108362, 109412, 109623, 109787, 110697, 110987, 112043, 112142, 114253, 114437, 115067,
  116773, 116783, 117102, 117277, 117613, 117657, 117872, 117937, 118278, 119043, 119057, 119078, 120693, 120812, 120968, 121323,
  121557, 121778, 124417, 124777, 124788, 125043, 126387, 126517, 127058, 127388, 127493, 127728, 128057, 128288, 128717, 129058
]

private def positions2 : Array ℕ := #[
  130027, 131172, 131363, 131678, 132243, 133937, 134182, 134317, 135172, 135722, 138942, 139033, 139323, 139855, 140027, 140433,
  140463, 140533, 141213, 141373, 141717, 141857, 141997, 142522, 142962, 143327, 144082, 145032, 145613, 147412, 149078, 149080,
  149403, 149507, 150803, 152167, 153082, 153663, 153908, 153953, 154118, 154183, 154447, 154657, 155478, 155492, 155653, 157187
]

private def positions3 : Array ℕ := #[
  157537, 157642, 158122, 158447, 158628, 158822, 159552, 161807, 162137, 162507, 162598, 162702, 162878, 162892, 163752, 164347,
  164968, 165202, 165468, 166063, 167603, 167637, 168153, 169087, 169583, 169602, 171667, 171718, 171747, 174302, 174357, 174917,
  175407, 176213, 176437, 177753, 178163, 179117, 179572, 180483, 180923, 180987, 182568, 182912, 182937, 183532, 183707, 183983
]

private def positions4 : Array ℕ := #[
  185123, 186447, 189153, 189687, 190532, 191302, 192298, 192662, 193447, 193573, 194587, 194697, 194728, 195355, 195862, 196142,
  196197, 196758, 196797, 197667, 197737, 197828, 198092, 199002, 199123, 199852, 200047, 202308, 203023, 203253, 203552, 206863,
  210097, 210167, 211812, 212262, 212318, 212330, 212813, 213503, 213632, 214013, 214647, 214738, 215573, 215837, 216418, 217267
]

private def positions5 : Array ℕ := #[
  218472, 218563, 219143, 219403, 219897, 220422, 220807, 220898, 221013, 223747, 223763, 225583, 225658, 225977, 226617, 226827,
  227433, 227828, 228187, 229643, 230117, 230432, 231268, 232262, 233053, 234352, 235307, 235467, 235808, 236308, 238323, 238398,
  238827, 238982, 239133, 239423, 239672, 240312, 240543, 241677, 242633, 242752, 242873, 243662, 243728, 245638, 245813, 245923
]

private def positions6 : Array ℕ := #[
  245967, 246738, 246847, 247262, 248023, 249552, 250462, 250553, 250608, 252982, 254382, 255912, 257363, 257797, 258187, 258847,
  259377, 260297, 262607, 263517, 264333, 264928, 266930, 268305, 270563, 270817, 273302, 273303, 273618, 273622, 273717, 273758,
  273912, 274597, 275067, 275092, 275172, 275213, 275393, 275752, 279572, 279847, 279880, 280303, 280330, 280398, 281102, 281647
]

private def positions7 : Array ℕ := #[
  281672, 281805, 284313, 284642, 284818, 287447, 288637, 289323, 290632, 290837, 290863, 292553, 292802, 292893, 293057, 294478,
  295037, 295332, 296498, 297298, 297898, 298327, 298712, 306622, 307792, 310802, 310897, 311912, 312397, 312573, 312748, 313952,
  314887, 314953, 315202, 315253, 315708, 315937, 316423, 316548, 317248, 318418, 319180, 319248, 320412, 321182, 321218, 321908
]

private def positions8 : Array ℕ := #[
  322407, 323018, 326938, 327603, 330562, 330983, 332828, 333418, 335778, 336142, 338368, 340773, 342162, 342918, 344637, 346677
]

private def positions : Array (Array ℕ) := #[
  positions0, positions1, positions2, positions3, positions4, positions5, positions6, positions7, positions8
]

private def counts0 : Array ℕ := #[
  410, 404, 410, 412, 404, 412, 416, 414, 414, 408, 428, 428, 408, 430, 424, 422,
  424, 422, 432, 406, 418, 418, 402, 406, 402, 426, 430, 420, 436, 426, 442, 416,
  440, 442, 444, 420, 440, 446, 432, 450, 448, 452, 444, 450, 454, 436, 446, 462
]

private def counts1 : Array ℕ := #[
  458, 460, 448, 462, 434, 460, 438, 434, 452, 464, 464, 454, 470, 472, 474, 458,
  466, 456, 456, 482, 482, 480, 470, 476, 480, 476, 466, 438, 488, 474, 472, 478,
  488, 486, 468, 478, 494, 486, 468, 496, 484, 492, 494, 492, 504, 496, 498, 508
]

private def counts2 : Array ℕ := #[
  508, 506, 498, 506, 500, 502, 500, 516, 514, 516, 510, 510, 524, 512, 490, 526,
  512, 490, 518, 504, 530, 530, 484, 524, 502, 518, 532, 532, 526, 538, 528, 514,
  540, 522, 546, 546, 522, 534, 540, 544, 544, 548, 542, 520, 534, 542, 538, 560
]

private def counts3 : Array ℕ := #[
  536, 550, 528, 548, 552, 552, 520, 554, 562, 554, 556, 562, 566, 550, 568, 568,
  572, 574, 570, 556, 574, 536, 564, 572, 564, 560, 558, 570, 576, 580, 586, 558,
  584, 584, 566, 594, 582, 588, 582, 580, 586, 590, 576, 578, 602, 600, 594, 590
]

private def counts4 : Array ℕ := #[
  578, 588, 606, 600, 610, 592, 614, 596, 602, 592, 604, 614, 608, 598, 606, 610,
  596, 622, 612, 626, 622, 598, 620, 604, 620, 616, 612, 616, 632, 608, 626, 632,
  634, 644, 638, 642, 628, 630, 618, 648, 634, 640, 640, 642, 630, 652, 644, 646
]

private def counts5 : Array ℕ := #[
  650, 648, 636, 646, 656, 662, 636, 658, 628, 652, 658, 660, 660, 638, 618, 624,
  668, 666, 624, 656, 674, 650, 666, 676, 662, 672, 664, 654, 670, 682, 676, 672,
  664, 684, 682, 670, 678, 690, 654, 678, 696, 694, 692, 684, 680, 688, 668, 690
]

private def counts6 : Array ℕ := #[
  688, 696, 686, 686, 674, 694, 680, 706, 698, 710, 710, 712, 692, 700, 712, 698,
  718, 704, 718, 722, 726, 706, 700, 722, 730, 734, 732, 708, 714, 726, 702, 728,
  730, 724, 736, 704, 740, 728, 732, 716, 734, 708, 744, 702, 720, 740, 716, 744
]

private def counts7 : Array ℕ := #[
  714, 720, 750, 738, 724, 748, 756, 742, 748, 750, 736, 756, 754, 764, 754, 766,
  758, 766, 758, 742, 746, 764, 752, 772, 752, 762, 778, 782, 778, 782, 774, 792,
  786, 738, 762, 774, 780, 746, 760, 768, 780, 794, 772, 770, 792, 770, 768, 788
]

private def counts8 : Array ℕ := #[
  794, 760, 790, 776, 796, 800, 786, 790, 800, 776, 784, 784, 796, 798, 798, 788
]

private def counts : Array (Array ℕ) := #[
  counts0, counts1, counts2, counts3, counts4, counts5, counts6, counts7, counts8
]

private def seek0 : Array ℕ := #[
  22, 24, 1, 4, 19, 23, 9, 12, 0, 2, 3, 5, 7, 8, 6, 31,
  20, 21, 27, 35, 15, 17, 14, 16, 25, 29, 10, 11, 13, 26, 18, 38,
  52, 55, 28, 45, 54, 75, 32, 36, 30, 33, 34, 42, 37, 46, 40, 50
]

private def seek1 : Array ℕ := #[
  39, 43, 41, 56, 44, 59, 65, 66, 48, 63, 49, 53, 47, 51, 57, 58,
  64, 74, 82, 86, 60, 70, 61, 78, 62, 77, 71, 73, 79, 83, 69, 72,
  67, 68, 88, 118, 81, 85, 76, 80, 110, 113, 89, 91, 84, 90, 87, 93
]

private def seek2 : Array ℕ := #[
  94, 98, 100, 102, 101, 120, 92, 115, 97, 99, 95, 96, 106, 107, 109, 112,
  104, 127, 103, 105, 114, 121, 139, 150, 129, 132, 108, 119, 111, 124, 126, 146,
  116, 117, 122, 123, 133, 140, 144, 165, 125, 142, 128, 134, 138, 141, 135, 136
]

private def seek3 : Array ℕ := #[
  130, 131, 137, 147, 145, 157, 148, 149, 151, 153, 154, 163, 170, 175, 143, 169,
  152, 155, 166, 168, 156, 178, 158, 159, 162, 171, 160, 167, 161, 164, 172, 186,
  187, 192, 173, 183, 180, 182, 176, 177, 174, 184, 181, 193, 185, 191, 197, 201
]

private def seek4 : Array ℕ := #[
  179, 190, 199, 208, 205, 213, 189, 195, 188, 200, 202, 215, 194, 206, 204, 221,
  196, 207, 210, 218, 198, 203, 217, 219, 230, 254, 214, 216, 209, 212, 255, 258,
  211, 222, 228, 248, 229, 236, 220, 223, 224, 232, 242, 246, 226, 253, 233, 234
]

private def seek5 : Array ℕ := #[
  227, 235, 225, 238, 239, 243, 231, 241, 240, 261, 237, 249, 267, 278, 244, 259,
  247, 250, 251, 252, 245, 264, 266, 272, 257, 262, 256, 286, 268, 275, 265, 271,
  260, 292, 263, 270, 276, 279, 284, 294, 269, 274, 273, 283, 290, 291, 285, 288
]

private def seek6 : Array ℕ := #[
  277, 287, 282, 300, 281, 293, 280, 289, 296, 303, 301, 310, 318, 331, 305, 323,
  295, 309, 315, 329, 297, 298, 299, 302, 316, 336, 327, 334, 304, 306, 332, 337,
  307, 311, 321, 340, 308, 317, 319, 325, 312, 320, 314, 326, 313, 328, 322, 346
]

private def seek7 : Array ℕ := #[
  339, 369, 324, 333, 343, 355, 330, 335, 356, 373, 341, 344, 338, 345, 358, 360,
  348, 350, 342, 347, 352, 354, 374, 385, 361, 370, 349, 357, 351, 353, 375, 382,
  379, 381, 359, 378, 366, 371, 387, 393, 362, 364, 372, 376, 363, 365, 394, 395
]

private def seek8 : Array ℕ := #[
  368, 390, 383, 399, 386, 391, 367, 380, 377, 384, 388, 396, 397, 398, 389, 392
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
    digit (locate i) = 2 * (i / 2) + 402 ∧ (i + 1 < entries → pos i < pos (i + 1)))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem valid_table : (List.range entries).all valid = true := by
  decide +kernel

private theorem data_ok {i : ℕ} (hi : i < entries) :
    0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = 2 * (i / 2) + 402 ∧ (i + 1 < entries → pos i < pos (i + 1)) :=
  of_decide_eq_true (List.all_eq_true.mp valid_table i (List.mem_range.mpr hi))


private def window (i : ℕ) : Bool :=
  let n := 2 * i + 402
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
    r (pos (locate i)) = 2 * (i / 2) + 402 := by
  have h := data_ok hi
  have hl := h.2.2.2.1
  rw [r_eq_read _ (data_ok hl).2.1.le, decoded hl]
  exact h.2.2.2.2.1

theorem two_above (n : ℕ) (hn : 400 < n) (hn' : n ≤ 800) (hp : Even n) :
    ∃ u v : ℕ, n^2 < 2*u ∧ u < v ∧ 2*v ≤ n^2 + 138*n ∧ r u = n ∧ r v = n := by
  obtain ⟨q,hq⟩ := hp
  let i := (n - 402) / 2
  have hi : i < 200 := by dsimp [i]; omega
  have en : 2 * i + 402 = n := by dsimp [i]; omega
  have hw : (2 * i + 402)^2 < 2 * pos (locate (2*i)) ∧ pos (locate (2*i)) < pos (locate (2*i+1)) ∧
      2 * pos (locate (2*i+1)) ≤ (2 * i + 402)^2 + 138*(2 * i + 402) :=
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

theorem OMA.solution : OMA.R_oeis_a254617_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn hn' hp
  obtain ⟨u, v, _, huv, _, _, hv⟩ := two_above n hn hn' hp
  exact ⟨v, by omega, (filtered_eq v).trans hv⟩
