import OMAReductions.R_oeis_a060464_R1_H2_R1_H1_R1_H2_R1

namespace OMA.OneModNine

/-!
All 73 integers under consideration have a representation, even without
the restrictions concerning cube factors and the distances from cubes.

The identity for 964 is credited to D. J. Bernstein (2001) in
https://www.asahi-net.or.jp/~KC2H-MSM/mathland/math04/matb0109.htm
For other large solutions such as 1108, the search used
d = x - y and 4 * (n + z^3) = d * (3 * (x + y)^2 + d^2),
allowing either sign for n. It tested cube roots of -n modulo d and
recovered x and y by a square test. Only the integer witnesses matter.
The kernel verifies the signed identities and the ordering of the table.
-/

private def triples : Array (ℤ × ℤ × ℤ) := #[
  (-21, 18, 16),  -- 667
  (201, -197, -78),  -- 676
  (7, 7, -1),  -- 685
  (11, -5, -8),  -- 694
  (9, 1, -3),  -- 703
  (12, 12, -14),  -- 712
  (10, 4, -7),  -- 721
  (9, 1, 0),  -- 730
  (-9, -9, 13),  -- 739
  (9, 3, -2),  -- 748
  (10, -3, -6),  -- 757
  (9, 4, -3),  -- 766
  (7, 6, 6),  -- 775
  (10, 0, -6),  -- 784
  (9, 4, 0),  -- 793
  (-4, -11, 13),  -- 802
  (11, -2, -8),  -- 811
  (11, 1, -8),  -- 820
  (429, -353, -327),  -- 829
  (17, -14, -11),  -- 838
  (8, 7, -2),  -- 847
  (9, 7, -6),  -- 856
  (-1, -11, 13),  -- 865
  (12, -5, -9),  -- 874
  (11, 4, -8),  -- 883
  (18, -17, -3),  -- 892
  (-8, -11, 14),  -- 901
  (35, -29, -26),  -- 910
  (8, 7, 4),  -- 919
  (10, -2, -4),  -- 928
  (10, 1, -4),  -- 937
  (10, -3, -3),  -- 946
  (1222, -1189, -524),  -- 955
  (31384771, 296520910, -296638063),  -- 964
  (10, 0, -3),  -- 973
  (-197039, 196988, 18109),  -- 982
  (12, -2, -9),  -- 991
  (12, 10, -12),  -- 1000
  (10, 2, 1),  -- 1009
  (-89, 74, 67),  -- 1018
  (10, 3, 0),  -- 1027
  (293, -266, -185),  -- 1036
  (9, 7, -3),  -- 1045
  (10, 3, 3),  -- 1054
  (12, 4, -9),  -- 1063
  (10, 4, 2),  -- 1072
  (11, -5, -5),  -- 1081
  (-37, 31, 28),  -- 1090
  (9, 7, 3),  -- 1099
  (-4884213, 4396897, 3158568),  -- 1108
  (10, 5, -2),  -- 1117
  (12, 9, -11),  -- 1126
  (-8, -12, 15),  -- 1135
  (-169916, 169884, 14046),  -- 1144
  (-42, 34, 33),  -- 1153
  (11, 7, -8),  -- 1162
  (22, -21, -6),  -- 1171
  (40, -37, -23),  -- 1180
  (12, -3, -8),  -- 1189
  (11, -2, -5),  -- 1198
  (11, 1, -5),  -- 1207
  (12, 0, -8),  -- 1216
  (-23, 22, 14),  -- 1225
  (21, -20, -3),  -- 1234
  (12, 3, -8),  -- 1243
  (-6, -9, 13),  -- 1252
  (4, -10, 13),  -- 1261
  (11, 4, -5),  -- 1270
  (10, 7, -4),  -- 1279
  (9, 7, 6),  -- 1288
  (438, -420, -215),  -- 1297
  (31, -29, -16),  -- 1306
  (11, -2, -2)  -- 1315
]

private def row (i : Fin 73) : ℤ × ℤ × ℤ :=
  triples[i.val]?.getD (0, 0, 0)

private theorem cert : ∀ i : Fin 73,
    ((667 + 9 * i.val : ℕ) : ℤ) = (row i).1 ^ 3 + (row i).2.1 ^ 3 + (row i).2.2 ^ 3 := by
  decide +kernel

theorem interval (n : ℕ) (lo : 660 < n) (hi : n ≤ 1320) (res : n % 9 = 1) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  let i : Fin 73 := ⟨n / 9 - 74, by omega⟩
  have e : n = 667 + 9 * i.val := by dsimp [i]; omega
  exact ⟨(row i).1, (row i).2.1, (row i).2.2, (congrArg Nat.cast e).trans (cert i)⟩

end OMA.OneModNine

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi res _ _ _
  exact OMA.OneModNine.interval n lo hi res
