import OMAReductions.R_oeis_a060464_R1_H2_R1_H3_R1_H2_R1

namespace OMA.SevenCubesTable

/-!
All 73 integers under consideration have a representation, even without
the restrictions concerning cube factors and the distances from cubes.

For the larger solutions, including 754 and 1285, the search used
d = x - y and 4 * (n + z^3) = d * (3 * (x + y)^2 + d^2),
allowing either sign for n. It tested cube roots of -n modulo d and
recovered x and y by a square test. Only the integer witnesses matter.
The kernel verifies the signed identities and the ordering of the table.
-/

private def triples : Array (ℤ × ℤ × ℤ) := #[
  (12, -4, -10),  -- 664
  (9, 2, -4),  -- 673
  (-1384, 1313, 729),  -- 682
  (-637, 614, 300),  -- 691
  (-15, 11, 14),  -- 700
  (23, -21, -13),  -- 709
  (-3343, 3293, 1182),  -- 718
  (12, -1, -10),  -- 727
  (12, 2, -10),  -- 736
  (9, 2, 2),  -- 745
  (3934790, -3912759, -1005823),  -- 754
  (-204, 203, 50),  -- 763
  (11, -6, -7),  -- 772
  (957, -940, -358),  -- 781
  (9, 5, -4),  -- 790
  (-601, 506, 444),  -- 799
  (8, 8, -6),  -- 808
  (17, -16, 0),  -- 817
  (1592, -1335, -1183),  -- 826
  (15, -13, -7),  -- 835
  (17, -16, 3),  -- 844
  (12, 5, -10),  -- 853
  (12, 11, -13),  -- 862
  (-559, 555, 155),  -- 871
  (-16935, 16898, 3167),  -- 880
  (-288, 233, 224),  -- 889
  (9, 8, -7),  -- 898
  (-88, 83, 48),  -- 907
  (-37, 36, 17),  -- 916
  (20, -19, -6),  -- 925
  (11, 11, -12),  -- 934
  (-25, 24, 14),  -- 943
  (-4, -12, 14),  -- 952
  (11, -3, -7),  -- 961
  (45, -43, -22),  -- 970
  (9, 5, 5),  -- 979
  (11, 0, -7),  -- 988
  (8, 8, -3),  -- 997
  (59, -58, -21),  -- 1006
  (11, 3, -7),  -- 1015
  (8, 8, 0),  -- 1024
  (17, -16, 6),  -- 1033
  (12, -7, -7),  -- 1042
  (11, -4, -6),  -- 1051
  (11, 9, -10),  -- 1060
  (21, -16, -16),  -- 1069
  (1589, -1290, -1231),  -- 1078
  (-24, 23, 14),  -- 1087
  (26, -22, -18),  -- 1096
  (137, -130, -72),  -- 1105
  (11, 8, -9),  -- 1114
  (11, 2, -6),  -- 1123
  (-36, 35, 17),  -- 1132
  (5, -12, 14),  -- 1141
  (-2803, 2753, 1050),  -- 1150
  (-186, 152, 143),  -- 1159
  (20, -19, 3),  -- 1168
  (9, 8, -4),  -- 1177
  (15, -13, 2),  -- 1186
  (17, -15, -7),  -- 1195
  (11, 6, -7),  -- 1204
  (-187, 156, 140),  -- 1213
  (26, -25, -9),  -- 1222
  (-48, 47, 20),  -- 1231
  (12, 8, -10),  -- 1240
  (9, 8, 2),  -- 1249
  (27303, -25900, -14389),  -- 1258
  (11, 0, -4),  -- 1267
  (14, -13, 9),  -- 1276
  (1142993, -1141891, -162801),  -- 1285
  (11, 3, -4),  -- 1294
  (11, -1, -3),  -- 1303
  (11, 2, -3)  -- 1312
]

private def row (i : Fin 73) : ℤ × ℤ × ℤ :=
  triples[i.val]?.getD (0, 0, 0)

private theorem cert : ∀ i : Fin 73,
    ((664 + 9 * i.val : ℕ) : ℤ) = (row i).1 ^ 3 + (row i).2.1 ^ 3 + (row i).2.2 ^ 3 := by
  decide +kernel

theorem interval (n : ℕ) (lo : 660 < n) (hi : n ≤ 1320) (res : n % 9 = 7) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  let i : Fin 73 := ⟨n / 9 - 73, by omega⟩
  have e : n = 664 + 9 * i.val := by dsimp [i]; omega
  exact ⟨(row i).1, (row i).2.1, (row i).2.2, (congrArg Nat.cast e).trans (cert i)⟩

end OMA.SevenCubesTable

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi res _ _ _
  exact OMA.SevenCubesTable.interval n lo hi res
