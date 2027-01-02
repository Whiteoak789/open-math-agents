import OMAReductions.R_oeis_a060464_R1_H2_R1_H4_R1_H2_R1

namespace OMA.CubeTable

/-!
All 73 integers under consideration have a representation, even without
the restrictions concerning cube factors and the distances from cubes.

The identity for 971 is also recorded by Gardiner, Lazarus and Stein,
Math. Comp. 18 (1964), p. 413, https://www.jstor.org/stable/2003763.
For 1034 one can set d = x - y and solve
4 * (1034 + z^3) = d * (3 * (x + y)^2 + d^2)
with d = 82 and z = 3248. The remaining entries came from a small search.
The kernel verifies the signed identities and the ordering of the table.
-/

private def triples : Array (ℤ × ℤ × ℤ) := #[
  (10, 2, -7),  -- 665
  (11, 7, -10),  -- 674
  (27, -25, -15),  -- 683
  (9, 3, -4),  -- 692
  (12, -3, -10),  -- 701
  (9, 2, -3),  -- 710
  (104, -84, -81),  -- 719
  (12, 0, -10),  -- 728
  (9, 2, 0),  -- 737
  (-23, 20, 17),  -- 746
  (12, 3, -10),  -- 755
  (9, 3, 2),  -- 764
  (-94, 93, 30),  -- 773
  (10, 5, -7),  -- 782
  (8, 7, -4),  -- 791
  (-6, -12, 14),  -- 800
  (17, -16, -2),  -- 809
  (11, 6, -9),  -- 818
  (11, 2, -8),  -- 827
  (-706, 695, 253),  -- 836
  (-16, 14, 13),  -- 845
  (9, 5, 0),  -- 854
  (11, -5, -7),  -- 863
  (10, -4, -4),  -- 872
  (9, 6, -4),  -- 881
  (14, -13, 7),  -- 890
  (11, -6, -6),  -- 899
  (-1093, 1092, 153),  -- 908
  (35, -31, -23),  -- 917
  (-385, 351, 240),  -- 926
  (12, -4, -9),  -- 935
  (12, 6, -10),  -- 944
  (9, 6, 2),  -- 953
  (15, -13, -6),  -- 962
  (7423, 55643, -55687),  -- 971
  (11, -2, -7),  -- 980
  (11, 1, -7),  -- 989
  (12, -1, -9),  -- 998
  (12, 2, -9),  -- 1007
  (10, 2, 2),  -- 1016
  (9, 8, -6),  -- 1025
  (11843, -11761, -3248),  -- 1034
  (3, -12, 14),  -- 1043
  (11, 4, -7),  -- 1052
  (10, 5, -4),  -- 1061
  (9, 6, 5),  -- 1070
  (-378, 312, 287),  -- 1079
  (11, -3, -6),  -- 1088
  (-15, 14, 12),  -- 1097
  (-28, 27, 15),  -- 1106
  (11, 0, -6),  -- 1115
  (12, 5, -9),  -- 1124
  (10, 5, 2),  -- 1133
  (11, 3, -6),  -- 1142
  (15, -13, -3),  -- 1151
  (17, -16, 7),  -- 1160
  (12, -6, -7),  -- 1169
  (15, -13, 0),  -- 1178
  (-29, 26, 20),  -- 1187
  (-1, -10, 13),  -- 1196
  (11, -1, -5),  -- 1205
  (11, 2, -5),  -- 1214
  (-49, 40, 38),  -- 1223
  (6, -12, 14),  -- 1232
  (9, 8, 0),  -- 1241
  (10, 5, 5),  -- 1250
  (12, 12, -13),  -- 1259
  (11, 1, -4),  -- 1268
  (11, -3, -3),  -- 1277
  (-9, -9, 14),  -- 1286
  (444, -426, -217),  -- 1295
  (11, 0, -3),  -- 1304
  (26, -23, -16)  -- 1313
]

private def row (i : Fin 73) : ℤ × ℤ × ℤ :=
  triples[i.val]?.getD (0, 0, 0)

private theorem cert : ∀ i : Fin 73,
    ((665 + 9 * i.val : ℕ) : ℤ) = (row i).1 ^ 3 + (row i).2.1 ^ 3 + (row i).2.2 ^ 3 := by
  decide +kernel

theorem interval (n : ℕ) (lo : 660 < n) (hi : n ≤ 1320) (res : n % 9 = 8) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  let i : Fin 73 := ⟨n / 9 - 73, by omega⟩
  have e : n = 665 + 9 * i.val := by dsimp [i]; omega
  exact ⟨(row i).1, (row i).2.1, (row i).2.2, (congrArg Nat.cast e).trans (cert i)⟩

end OMA.CubeTable

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n lo hi res _ _ _
  exact OMA.CubeTable.interval n lo hi res
