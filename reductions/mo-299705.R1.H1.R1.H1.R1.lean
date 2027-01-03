import OMAReductions.R_mo_299705_R1_H1_R1

/-!
# More covering classes for the multiples of eight

Source: https://mathoverflow.net/questions/299705

For a prime p, both the bases and the exponents of f(m) are linear in m,
so by Fermat f(m) mod p is periodic in m with period p(p-1). Sieving the
multiples of eight by the eleven primes from 19 to 61 gives 148 new residue
classes (modulo lcm(8, p(p-1))) on which p divides f(m). Since
p < 2m+1 < f(m) there, f(m) is composite. This removes about a quarter of
the indices left in `mo-299705.R1.H1.R1.H1`. The rest is split by m mod 16.
-/

namespace OMA.R_mo_299705_R1_H1_R1_H1_R1

/-- Remaining multiples of sixteen after the covers by the primes 19 to 61. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 0 → m % 1368 ∉ ([352, 368, 384, 576, 744, 752, 1176, 1336] : List ℕ) → m % 2024 ∉ ([40, 176, 248, 944, 1128, 1168, 1616, 1664] : List ℕ) → m % 1624 ∉ ([24, 280, 432, 664, 680, 1296, 1576] : List ℕ) → m % 3720 ∉ ([24, 56, 368, 488, 952, 1072, 1152, 1168, 1184, 1552, 1560, 1624, 1728, 2416, 2456, 2632, 2792, 2840, 2968, 3544, 3608] : List ℕ) → m % 2664 ∉ ([560, 904, 1472, 1792, 1968, 2048, 2232, 2480] : List ℕ) → m % 1640 ∉ ([296, 560, 1016, 1416] : List ℕ) → m % 7224 ∉ ([512, 1672, 2256, 2272, 3024, 3080, 3232, 4280, 5872, 6056, 6072, 6992, 7144] : List ℕ) → m % 8648 ∉ ([176, 736, 1912, 3000, 3408, 3648, 3800, 4848, 5072, 6136, 7232, 7328, 7920, 8192, 8208, 8288, 8456, 8480, 8488] : List ℕ) → m % 5512 ∉ ([144, 640, 936, 960, 1024, 1056, 1136, 1912, 2272, 2472, 2760, 3000, 3856, 3928, 4312, 4400, 4704] : List ℕ) → m % 13688 ∉ ([224, 368, 1160, 1328, 1432, 1616, 1880, 3056, 3832, 3968, 6536, 6552, 7984, 8456, 8600, 9136, 9296, 9792, 10488, 10536, 10968, 11104, 11384, 11456, 11904, 12056, 12672, 12856, 12952, 12968, 13232] : List ℕ) → m % 7320 ∉ ([208, 1696, 1728, 2200, 2456, 3576, 3816, 5064, 5552, 5800, 6120, 7040] : List ℕ) → m % 16 = 0 → ¬ (OMA.S_mo_299705.f m).Prime

/-- Remaining indices eight modulo sixteen after the covers by the primes 19 to 61. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 0 → m % 1368 ∉ ([352, 368, 384, 576, 744, 752, 1176, 1336] : List ℕ) → m % 2024 ∉ ([40, 176, 248, 944, 1128, 1168, 1616, 1664] : List ℕ) → m % 1624 ∉ ([24, 280, 432, 664, 680, 1296, 1576] : List ℕ) → m % 3720 ∉ ([24, 56, 368, 488, 952, 1072, 1152, 1168, 1184, 1552, 1560, 1624, 1728, 2416, 2456, 2632, 2792, 2840, 2968, 3544, 3608] : List ℕ) → m % 2664 ∉ ([560, 904, 1472, 1792, 1968, 2048, 2232, 2480] : List ℕ) → m % 1640 ∉ ([296, 560, 1016, 1416] : List ℕ) → m % 7224 ∉ ([512, 1672, 2256, 2272, 3024, 3080, 3232, 4280, 5872, 6056, 6072, 6992, 7144] : List ℕ) → m % 8648 ∉ ([176, 736, 1912, 3000, 3408, 3648, 3800, 4848, 5072, 6136, 7232, 7328, 7920, 8192, 8208, 8288, 8456, 8480, 8488] : List ℕ) → m % 5512 ∉ ([144, 640, 936, 960, 1024, 1056, 1136, 1912, 2272, 2472, 2760, 3000, 3856, 3928, 4312, 4400, 4704] : List ℕ) → m % 13688 ∉ ([224, 368, 1160, 1328, 1432, 1616, 1880, 3056, 3832, 3968, 6536, 6552, 7984, 8456, 8600, 9136, 9296, 9792, 10488, 10536, 10968, 11104, 11384, 11456, 11904, 12056, 12672, 12856, 12952, 12968, 13232] : List ℕ) → m % 7320 ∉ ([208, 1696, 1728, 2200, 2456, 3576, 3816, 5064, 5552, 5800, 6120, 7040] : List ℕ) → m % 16 = 8 → ¬ (OMA.S_mo_299705.f m).Prime

theorem kill_19_352 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 352) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 352)) ^ (2 * (1368 * q + 352) + 1) ≡ 1 ^ 3 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 39) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 352) ^ (2 * (1368 * q + 352) + 1) ≡ 10 ^ 3 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 39) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 352) + 1) ^ (1368 * q + 352) ≡ 2 ^ 10 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 19) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 352) + 1) ^ (2 * (1368 * q + 352)) ≡ 2 ^ 2 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 39) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_368 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 368) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 368)) ^ (2 * (1368 * q + 368) + 1) ≡ 14 ^ 17 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 40) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 368) ^ (2 * (1368 * q + 368) + 1) ≡ 7 ^ 17 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 40) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 368) + 1) ^ (1368 * q + 368) ≡ 15 ^ 8 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 20) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 368) + 1) ^ (2 * (1368 * q + 368)) ≡ 15 ^ 16 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 40) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_384 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 384) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 384)) ^ (2 * (1368 * q + 384) + 1) ≡ 8 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 42) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 384) ^ (2 * (1368 * q + 384) + 1) ≡ 4 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 42) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 384) + 1) ^ (1368 * q + 384) ≡ 9 ^ 6 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 21) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 384) + 1) ^ (2 * (1368 * q + 384)) ≡ 9 ^ 12 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 42) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_576 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 576) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 576)) ^ (2 * (1368 * q + 576) + 1) ≡ 12 ^ 1 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 64) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 576) ^ (2 * (1368 * q + 576) + 1) ≡ 6 ^ 1 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 64) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 576) + 1) ^ (1368 * q + 576) ≡ 13 ^ 0 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 32) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 576) + 1) ^ (2 * (1368 * q + 576)) ≡ 13 ^ 0 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 64) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_744 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 744) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 744)) ^ (2 * (1368 * q + 744) + 1) ≡ 6 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 82) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 744) ^ (2 * (1368 * q + 744) + 1) ≡ 3 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 82) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 744) + 1) ^ (1368 * q + 744) ≡ 7 ^ 6 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 41) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 744) + 1) ^ (2 * (1368 * q + 744)) ≡ 7 ^ 12 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 82) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_752 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 752) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 752)) ^ (2 * (1368 * q + 752) + 1) ≡ 3 ^ 11 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 83) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 752) ^ (2 * (1368 * q + 752) + 1) ≡ 11 ^ 11 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 83) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 752) + 1) ^ (1368 * q + 752) ≡ 4 ^ 14 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 41) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 752) + 1) ^ (2 * (1368 * q + 752)) ≡ 4 ^ 10 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 83) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_1176 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 1176) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 1176)) ^ (2 * (1368 * q + 1176) + 1) ≡ 15 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 130) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 1176) ^ (2 * (1368 * q + 1176) + 1) ≡ 17 ^ 13 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 130) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 1176) + 1) ^ (1368 * q + 1176) ≡ 16 ^ 6 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 65) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 1176) + 1) ^ (2 * (1368 * q + 1176)) ≡ 16 ^ 12 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 130) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_19_1336 (q : ℕ) : 19 ∣ OMA.S_mo_299705.f (1368 * q + 1336) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1368 * q + 1336)) ^ (2 * (1368 * q + 1336) + 1) ≡ 12 ^ 9 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 148) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1368 * q + 1336) ^ (2 * (1368 * q + 1336) + 1) ≡ 6 ^ 9 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 148) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1368 * q + 1336) + 1) ^ (1368 * q + 1336) ≡ 13 ^ 4 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 76 * q + 74) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1368 * q + 1336) + 1) ^ (2 * (1368 * q + 1336)) ≡ 13 ^ 8 [MOD 19] := by
    apply OMA.R_mo_299705_R1.key (k := 152 * q + 148) 18
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_40 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 40) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 40)) ^ (2 * (2024 * q + 40) + 1) ≡ 11 ^ 15 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 3) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 40) ^ (2 * (2024 * q + 40) + 1) ≡ 17 ^ 15 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 3) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 40) + 1) ^ (2024 * q + 40) ≡ 12 ^ 18 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 1) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 40) + 1) ^ (2 * (2024 * q + 40)) ≡ 12 ^ 14 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 3) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_176 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 176) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 176)) ^ (2 * (2024 * q + 176) + 1) ≡ 7 ^ 1 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 16) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 176) ^ (2 * (2024 * q + 176) + 1) ≡ 15 ^ 1 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 16) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 176) + 1) ^ (2024 * q + 176) ≡ 8 ^ 0 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 8) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 176) + 1) ^ (2 * (2024 * q + 176)) ≡ 8 ^ 0 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 16) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_248 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 248) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 248)) ^ (2 * (2024 * q + 248) + 1) ≡ 13 ^ 13 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 22) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 248) ^ (2 * (2024 * q + 248) + 1) ≡ 18 ^ 13 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 22) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 248) + 1) ^ (2024 * q + 248) ≡ 14 ^ 6 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 11) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 248) + 1) ^ (2 * (2024 * q + 248)) ≡ 14 ^ 12 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 22) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_944 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 944) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 944)) ^ (2 * (2024 * q + 944) + 1) ≡ 2 ^ 19 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 85) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 944) ^ (2 * (2024 * q + 944) + 1) ≡ 1 ^ 19 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 85) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 944) + 1) ^ (2024 * q + 944) ≡ 3 ^ 20 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 42) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 944) + 1) ^ (2 * (2024 * q + 944)) ≡ 3 ^ 18 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 85) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_1128 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 1128) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 1128)) ^ (2 * (2024 * q + 1128) + 1) ≡ 2 ^ 13 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 102) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 1128) ^ (2 * (2024 * q + 1128) + 1) ≡ 1 ^ 13 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 102) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 1128) + 1) ^ (2024 * q + 1128) ≡ 3 ^ 6 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 51) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 1128) + 1) ^ (2 * (2024 * q + 1128)) ≡ 3 ^ 12 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 102) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_1168 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 1168) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 1168)) ^ (2 * (2024 * q + 1168) + 1) ≡ 13 ^ 5 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 106) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 1168) ^ (2 * (2024 * q + 1168) + 1) ≡ 18 ^ 5 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 106) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 1168) + 1) ^ (2024 * q + 1168) ≡ 14 ^ 2 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 53) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 1168) + 1) ^ (2 * (2024 * q + 1168)) ≡ 14 ^ 4 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 106) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_1616 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 1616) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 1616)) ^ (2 * (2024 * q + 1616) + 1) ≡ 12 ^ 21 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 146) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 1616) ^ (2 * (2024 * q + 1616) + 1) ≡ 6 ^ 21 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 146) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 1616) + 1) ^ (2024 * q + 1616) ≡ 13 ^ 10 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 73) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 1616) + 1) ^ (2 * (2024 * q + 1616)) ≡ 13 ^ 20 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 146) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_23_1664 (q : ℕ) : 23 ∣ OMA.S_mo_299705.f (2024 * q + 1664) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2024 * q + 1664)) ^ (2 * (2024 * q + 1664) + 1) ≡ 16 ^ 7 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 151) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2024 * q + 1664) ^ (2 * (2024 * q + 1664) + 1) ≡ 8 ^ 7 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 151) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2024 * q + 1664) + 1) ^ (2024 * q + 1664) ≡ 17 ^ 14 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 92 * q + 75) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2024 * q + 1664) + 1) ^ (2 * (2024 * q + 1664)) ≡ 17 ^ 6 [MOD 23] := by
    apply OMA.R_mo_299705_R1.key (k := 184 * q + 151) 22
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_24 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 24) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 24)) ^ (2 * (1624 * q + 24) + 1) ≡ 19 ^ 21 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 1) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 24) ^ (2 * (1624 * q + 24) + 1) ≡ 24 ^ 21 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 1) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 24) + 1) ^ (1624 * q + 24) ≡ 20 ^ 24 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 0) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 24) + 1) ^ (2 * (1624 * q + 24)) ≡ 20 ^ 20 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 1) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_280 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 280) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 280)) ^ (2 * (1624 * q + 280) + 1) ≡ 9 ^ 1 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 20) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 280) ^ (2 * (1624 * q + 280) + 1) ≡ 19 ^ 1 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 20) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 280) + 1) ^ (1624 * q + 280) ≡ 10 ^ 0 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 10) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 280) + 1) ^ (2 * (1624 * q + 280)) ≡ 10 ^ 0 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 20) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_432 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 432) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 432)) ^ (2 * (1624 * q + 432) + 1) ≡ 23 ^ 25 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 30) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 432) ^ (2 * (1624 * q + 432) + 1) ≡ 26 ^ 25 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 30) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 432) + 1) ^ (1624 * q + 432) ≡ 24 ^ 12 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 15) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 432) + 1) ^ (2 * (1624 * q + 432)) ≡ 24 ^ 24 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 30) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_664 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 664) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 664)) ^ (2 * (1624 * q + 664) + 1) ≡ 23 ^ 13 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 47) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 664) ^ (2 * (1624 * q + 664) + 1) ≡ 26 ^ 13 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 47) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 664) + 1) ^ (1624 * q + 664) ≡ 24 ^ 20 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 23) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 664) + 1) ^ (2 * (1624 * q + 664)) ≡ 24 ^ 12 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 47) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_680 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 680) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 680)) ^ (2 * (1624 * q + 680) + 1) ≡ 26 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 48) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 680) ^ (2 * (1624 * q + 680) + 1) ≡ 13 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 48) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 680) + 1) ^ (1624 * q + 680) ≡ 27 ^ 8 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 24) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 680) + 1) ^ (2 * (1624 * q + 680)) ≡ 27 ^ 16 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 48) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_1296 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 1296) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 1296)) ^ (2 * (1624 * q + 1296) + 1) ≡ 11 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 92) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 1296) ^ (2 * (1624 * q + 1296) + 1) ≡ 20 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 92) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 1296) + 1) ^ (1624 * q + 1296) ≡ 12 ^ 8 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 46) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 1296) + 1) ^ (2 * (1624 * q + 1296)) ≡ 12 ^ 16 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 92) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_29_1576 (q : ℕ) : 29 ∣ OMA.S_mo_299705.f (1624 * q + 1576) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1624 * q + 1576)) ^ (2 * (1624 * q + 1576) + 1) ≡ 20 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 112) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1624 * q + 1576) ^ (2 * (1624 * q + 1576) + 1) ≡ 10 ^ 17 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 112) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1624 * q + 1576) + 1) ^ (1624 * q + 1576) ≡ 21 ^ 8 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 58 * q + 56) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1624 * q + 1576) + 1) ^ (2 * (1624 * q + 1576)) ≡ 21 ^ 16 [MOD 29] := by
    apply OMA.R_mo_299705_R1.key (k := 116 * q + 112) 28
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_24 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 24) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 24)) ^ (2 * (3720 * q + 24) + 1) ≡ 17 ^ 19 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 1) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 24) ^ (2 * (3720 * q + 24) + 1) ≡ 24 ^ 19 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 1) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 24) + 1) ^ (3720 * q + 24) ≡ 18 ^ 24 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 0) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 24) + 1) ^ (2 * (3720 * q + 24)) ≡ 18 ^ 18 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 1) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_56 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 56) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 56)) ^ (2 * (3720 * q + 56) + 1) ≡ 19 ^ 23 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 3) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 56) ^ (2 * (3720 * q + 56) + 1) ≡ 25 ^ 23 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 3) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 56) + 1) ^ (3720 * q + 56) ≡ 20 ^ 26 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 1) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 56) + 1) ^ (2 * (3720 * q + 56)) ≡ 20 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 3) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_368 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 368) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 368)) ^ (2 * (3720 * q + 368) + 1) ≡ 23 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 24) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 368) ^ (2 * (3720 * q + 368) + 1) ≡ 27 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 24) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 368) + 1) ^ (3720 * q + 368) ≡ 24 ^ 8 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 12) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 368) + 1) ^ (2 * (3720 * q + 368)) ≡ 24 ^ 16 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 24) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_488 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 488) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 488)) ^ (2 * (3720 * q + 488) + 1) ≡ 15 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 32) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 488) ^ (2 * (3720 * q + 488) + 1) ≡ 23 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 32) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 488) + 1) ^ (3720 * q + 488) ≡ 16 ^ 8 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 16) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 488) + 1) ^ (2 * (3720 * q + 488)) ≡ 16 ^ 16 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 32) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_952 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 952) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 952)) ^ (2 * (3720 * q + 952) + 1) ≡ 13 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 63) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 952) ^ (2 * (3720 * q + 952) + 1) ≡ 22 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 63) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 952) + 1) ^ (3720 * q + 952) ≡ 14 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 31) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 952) + 1) ^ (2 * (3720 * q + 952)) ≡ 14 ^ 14 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 63) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1072 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1072) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1072)) ^ (2 * (3720 * q + 1072) + 1) ≡ 5 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 71) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1072) ^ (2 * (3720 * q + 1072) + 1) ≡ 18 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 71) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1072) + 1) ^ (3720 * q + 1072) ≡ 6 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 35) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1072) + 1) ^ (2 * (3720 * q + 1072)) ≡ 6 ^ 14 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 71) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1152 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1152) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1152)) ^ (2 * (3720 * q + 1152) + 1) ≡ 10 ^ 25 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 76) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1152) ^ (2 * (3720 * q + 1152) + 1) ≡ 5 ^ 25 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 76) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1152) + 1) ^ (3720 * q + 1152) ≡ 11 ^ 12 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 38) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1152) + 1) ^ (2 * (3720 * q + 1152)) ≡ 11 ^ 24 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 76) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1168 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1168) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1168)) ^ (2 * (3720 * q + 1168) + 1) ≡ 11 ^ 27 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 77) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1168) ^ (2 * (3720 * q + 1168) + 1) ≡ 21 ^ 27 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 77) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1168) + 1) ^ (3720 * q + 1168) ≡ 12 ^ 28 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 38) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1168) + 1) ^ (2 * (3720 * q + 1168)) ≡ 12 ^ 26 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 77) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1184 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1184) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1184)) ^ (2 * (3720 * q + 1184) + 1) ≡ 12 ^ 29 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 78) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1184) ^ (2 * (3720 * q + 1184) + 1) ≡ 6 ^ 29 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 78) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1184) + 1) ^ (3720 * q + 1184) ≡ 13 ^ 14 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 39) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1184) + 1) ^ (2 * (3720 * q + 1184)) ≡ 13 ^ 28 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 78) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1552 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1552) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1552)) ^ (2 * (3720 * q + 1552) + 1) ≡ 4 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 103) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1552) ^ (2 * (3720 * q + 1552) + 1) ≡ 2 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 103) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1552) + 1) ^ (3720 * q + 1552) ≡ 5 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 51) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1552) + 1) ^ (2 * (3720 * q + 1552)) ≡ 5 ^ 14 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 103) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1560 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1560) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1560)) ^ (2 * (3720 * q + 1560) + 1) ≡ 20 ^ 1 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 104) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1560) ^ (2 * (3720 * q + 1560) + 1) ≡ 10 ^ 1 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 104) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1560) + 1) ^ (3720 * q + 1560) ≡ 21 ^ 0 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 52) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1560) + 1) ^ (2 * (3720 * q + 1560)) ≡ 21 ^ 0 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 104) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1624 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1624) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1624)) ^ (2 * (3720 * q + 1624) + 1) ≡ 24 ^ 9 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 108) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1624) ^ (2 * (3720 * q + 1624) + 1) ≡ 12 ^ 9 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 108) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1624) + 1) ^ (3720 * q + 1624) ≡ 25 ^ 4 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 54) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1624) + 1) ^ (2 * (3720 * q + 1624)) ≡ 25 ^ 8 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 108) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_1728 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 1728) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 1728)) ^ (2 * (3720 * q + 1728) + 1) ≡ 15 ^ 7 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 115) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 1728) ^ (2 * (3720 * q + 1728) + 1) ≡ 23 ^ 7 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 115) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 1728) + 1) ^ (3720 * q + 1728) ≡ 16 ^ 18 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 57) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 1728) + 1) ^ (2 * (3720 * q + 1728)) ≡ 16 ^ 6 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 115) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2416 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2416) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2416)) ^ (2 * (3720 * q + 2416) + 1) ≡ 27 ^ 3 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 161) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2416) ^ (2 * (3720 * q + 2416) + 1) ≡ 29 ^ 3 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 161) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2416) + 1) ^ (3720 * q + 2416) ≡ 28 ^ 16 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 80) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2416) + 1) ^ (2 * (3720 * q + 2416)) ≡ 28 ^ 2 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 161) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2456 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2456) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2456)) ^ (2 * (3720 * q + 2456) + 1) ≡ 14 ^ 23 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 163) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2456) ^ (2 * (3720 * q + 2456) + 1) ≡ 7 ^ 23 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 163) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2456) + 1) ^ (3720 * q + 2456) ≡ 15 ^ 26 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 81) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2456) + 1) ^ (2 * (3720 * q + 2456)) ≡ 15 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 163) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2632 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2632) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2632)) ^ (2 * (3720 * q + 2632) + 1) ≡ 25 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 175) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2632) ^ (2 * (3720 * q + 2632) + 1) ≡ 28 ^ 15 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 175) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2632) + 1) ^ (3720 * q + 2632) ≡ 26 ^ 22 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 87) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2632) + 1) ^ (2 * (3720 * q + 2632)) ≡ 26 ^ 14 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 175) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2792 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2792) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2792)) ^ (2 * (3720 * q + 2792) + 1) ≡ 4 ^ 5 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 186) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2792) ^ (2 * (3720 * q + 2792) + 1) ≡ 2 ^ 5 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 186) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2792) + 1) ^ (3720 * q + 2792) ≡ 5 ^ 2 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 93) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2792) + 1) ^ (2 * (3720 * q + 2792)) ≡ 5 ^ 4 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 186) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2840 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2840) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2840)) ^ (2 * (3720 * q + 2840) + 1) ≡ 7 ^ 11 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 189) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2840) ^ (2 * (3720 * q + 2840) + 1) ≡ 19 ^ 11 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 189) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2840) + 1) ^ (3720 * q + 2840) ≡ 8 ^ 20 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 94) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2840) + 1) ^ (2 * (3720 * q + 2840)) ≡ 8 ^ 10 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 189) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_2968 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 2968) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 2968)) ^ (2 * (3720 * q + 2968) + 1) ≡ 15 ^ 27 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 197) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 2968) ^ (2 * (3720 * q + 2968) + 1) ≡ 23 ^ 27 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 197) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 2968) + 1) ^ (3720 * q + 2968) ≡ 16 ^ 28 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 98) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 2968) + 1) ^ (2 * (3720 * q + 2968)) ≡ 16 ^ 26 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 197) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_3544 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 3544) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 3544)) ^ (2 * (3720 * q + 3544) + 1) ≡ 20 ^ 9 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 236) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 3544) ^ (2 * (3720 * q + 3544) + 1) ≡ 10 ^ 9 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 236) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 3544) + 1) ^ (3720 * q + 3544) ≡ 21 ^ 4 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 118) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 3544) + 1) ^ (2 * (3720 * q + 3544)) ≡ 21 ^ 8 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 236) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_31_3608 (q : ℕ) : 31 ∣ OMA.S_mo_299705.f (3720 * q + 3608) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (3720 * q + 3608)) ^ (2 * (3720 * q + 3608) + 1) ≡ 24 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 240) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (3720 * q + 3608) ^ (2 * (3720 * q + 3608) + 1) ≡ 12 ^ 17 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 240) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (3720 * q + 3608) + 1) ^ (3720 * q + 3608) ≡ 25 ^ 8 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 124 * q + 120) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (3720 * q + 3608) + 1) ^ (2 * (3720 * q + 3608)) ≡ 25 ^ 16 [MOD 31] := by
    apply OMA.R_mo_299705_R1.key (k := 248 * q + 240) 30
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_560 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 560) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 560)) ^ (2 * (2664 * q + 560) + 1) ≡ 10 ^ 5 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 31) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 560) ^ (2 * (2664 * q + 560) + 1) ≡ 5 ^ 5 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 31) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 560) + 1) ^ (2664 * q + 560) ≡ 11 ^ 20 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 15) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 560) + 1) ^ (2 * (2664 * q + 560)) ≡ 11 ^ 4 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 31) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_904 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 904) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 904)) ^ (2 * (2664 * q + 904) + 1) ≡ 32 ^ 9 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 50) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 904) ^ (2 * (2664 * q + 904) + 1) ≡ 16 ^ 9 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 50) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 904) + 1) ^ (2664 * q + 904) ≡ 33 ^ 4 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 25) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 904) + 1) ^ (2 * (2664 * q + 904)) ≡ 33 ^ 8 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 50) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_1472 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 1472) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 1472)) ^ (2 * (2664 * q + 1472) + 1) ≡ 21 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 81) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 1472) ^ (2 * (2664 * q + 1472) + 1) ≡ 29 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 81) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 1472) + 1) ^ (2664 * q + 1472) ≡ 22 ^ 32 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 40) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 1472) + 1) ^ (2 * (2664 * q + 1472)) ≡ 22 ^ 28 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 81) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_1792 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 1792) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 1792)) ^ (2 * (2664 * q + 1792) + 1) ≡ 32 ^ 21 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 99) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 1792) ^ (2 * (2664 * q + 1792) + 1) ≡ 16 ^ 21 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 99) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 1792) + 1) ^ (2664 * q + 1792) ≡ 33 ^ 28 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 49) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 1792) + 1) ^ (2 * (2664 * q + 1792)) ≡ 33 ^ 20 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 99) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_1968 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 1968) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 1968)) ^ (2 * (2664 * q + 1968) + 1) ≡ 14 ^ 13 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 109) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 1968) ^ (2 * (2664 * q + 1968) + 1) ≡ 7 ^ 13 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 109) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 1968) + 1) ^ (2664 * q + 1968) ≡ 15 ^ 24 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 54) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 1968) + 1) ^ (2 * (2664 * q + 1968)) ≡ 15 ^ 12 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 109) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_2048 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 2048) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 2048)) ^ (2 * (2664 * q + 2048) + 1) ≡ 26 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 113) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 2048) ^ (2 * (2664 * q + 2048) + 1) ≡ 13 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 113) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 2048) + 1) ^ (2664 * q + 2048) ≡ 27 ^ 32 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 56) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 2048) + 1) ^ (2 * (2664 * q + 2048)) ≡ 27 ^ 28 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 113) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_2232 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 2232) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 2232)) ^ (2 * (2664 * q + 2232) + 1) ≡ 24 ^ 1 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 124) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 2232) ^ (2 * (2664 * q + 2232) + 1) ≡ 12 ^ 1 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 124) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 2232) + 1) ^ (2664 * q + 2232) ≡ 25 ^ 0 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 62) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 2232) + 1) ^ (2 * (2664 * q + 2232)) ≡ 25 ^ 0 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 124) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_37_2480 (q : ℕ) : 37 ∣ OMA.S_mo_299705.f (2664 * q + 2480) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (2664 * q + 2480)) ^ (2 * (2664 * q + 2480) + 1) ≡ 2 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 137) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (2664 * q + 2480) ^ (2 * (2664 * q + 2480) + 1) ≡ 1 ^ 29 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 137) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (2664 * q + 2480) + 1) ^ (2664 * q + 2480) ≡ 3 ^ 32 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 74 * q + 68) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (2664 * q + 2480) + 1) ^ (2 * (2664 * q + 2480)) ≡ 3 ^ 28 [MOD 37] := by
    apply OMA.R_mo_299705_R1.key (k := 148 * q + 137) 36
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_41_296 (q : ℕ) : 41 ∣ OMA.S_mo_299705.f (1640 * q + 296) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1640 * q + 296)) ^ (2 * (1640 * q + 296) + 1) ≡ 18 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 14) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1640 * q + 296) ^ (2 * (1640 * q + 296) + 1) ≡ 9 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 14) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1640 * q + 296) + 1) ^ (1640 * q + 296) ≡ 19 ^ 16 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 41 * q + 7) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1640 * q + 296) + 1) ^ (2 * (1640 * q + 296)) ≡ 19 ^ 32 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 14) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_41_560 (q : ℕ) : 41 ∣ OMA.S_mo_299705.f (1640 * q + 560) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1640 * q + 560)) ^ (2 * (1640 * q + 560) + 1) ≡ 13 ^ 1 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 28) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1640 * q + 560) ^ (2 * (1640 * q + 560) + 1) ≡ 27 ^ 1 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 28) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1640 * q + 560) + 1) ^ (1640 * q + 560) ≡ 14 ^ 0 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 41 * q + 14) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1640 * q + 560) + 1) ^ (2 * (1640 * q + 560)) ≡ 14 ^ 0 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 28) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_41_1016 (q : ℕ) : 41 ∣ OMA.S_mo_299705.f (1640 * q + 1016) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1640 * q + 1016)) ^ (2 * (1640 * q + 1016) + 1) ≡ 23 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 50) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1640 * q + 1016) ^ (2 * (1640 * q + 1016) + 1) ≡ 32 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 50) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1640 * q + 1016) + 1) ^ (1640 * q + 1016) ≡ 24 ^ 16 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 41 * q + 25) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1640 * q + 1016) + 1) ^ (2 * (1640 * q + 1016)) ≡ 24 ^ 32 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 50) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_41_1416 (q : ℕ) : 41 ∣ OMA.S_mo_299705.f (1640 * q + 1416) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (1640 * q + 1416)) ^ (2 * (1640 * q + 1416) + 1) ≡ 3 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 70) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (1640 * q + 1416) ^ (2 * (1640 * q + 1416) + 1) ≡ 22 ^ 33 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 70) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (1640 * q + 1416) + 1) ^ (1640 * q + 1416) ≡ 4 ^ 16 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 41 * q + 35) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (1640 * q + 1416) + 1) ^ (2 * (1640 * q + 1416)) ≡ 4 ^ 32 [MOD 41] := by
    apply OMA.R_mo_299705_R1.key (k := 82 * q + 70) 40
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_512 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 512) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 512)) ^ (2 * (7224 * q + 512) + 1) ≡ 35 ^ 17 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 24) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 512) ^ (2 * (7224 * q + 512) + 1) ≡ 39 ^ 17 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 24) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 512) + 1) ^ (7224 * q + 512) ≡ 36 ^ 8 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 12) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 512) + 1) ^ (2 * (7224 * q + 512)) ≡ 36 ^ 16 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 24) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_1672 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 1672) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 1672)) ^ (2 * (7224 * q + 1672) + 1) ≡ 33 ^ 27 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 79) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 1672) ^ (2 * (7224 * q + 1672) + 1) ≡ 38 ^ 27 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 79) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 1672) + 1) ^ (7224 * q + 1672) ≡ 34 ^ 34 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 39) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 1672) + 1) ^ (2 * (7224 * q + 1672)) ≡ 34 ^ 26 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 79) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_2256 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 2256) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 2256)) ^ (2 * (7224 * q + 2256) + 1) ≡ 40 ^ 19 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 107) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 2256) ^ (2 * (7224 * q + 2256) + 1) ≡ 20 ^ 19 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 107) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 2256) + 1) ^ (7224 * q + 2256) ≡ 41 ^ 30 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 53) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 2256) + 1) ^ (2 * (7224 * q + 2256)) ≡ 41 ^ 18 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 107) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_2272 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 2272) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 2272)) ^ (2 * (7224 * q + 2272) + 1) ≡ 29 ^ 9 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 108) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 2272) ^ (2 * (7224 * q + 2272) + 1) ≡ 36 ^ 9 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 108) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 2272) + 1) ^ (7224 * q + 2272) ≡ 30 ^ 4 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 54) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 2272) + 1) ^ (2 * (7224 * q + 2272)) ≡ 30 ^ 8 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 108) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_3024 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 3024) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 3024)) ^ (2 * (7224 * q + 3024) + 1) ≡ 28 ^ 1 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 144) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 3024) ^ (2 * (7224 * q + 3024) + 1) ≡ 14 ^ 1 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 144) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 3024) + 1) ^ (7224 * q + 3024) ≡ 29 ^ 0 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 72) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 3024) + 1) ^ (2 * (7224 * q + 3024)) ≡ 29 ^ 0 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 144) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_3080 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 3080) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 3080)) ^ (2 * (7224 * q + 3080) + 1) ≡ 11 ^ 29 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 146) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 3080) ^ (2 * (7224 * q + 3080) + 1) ≡ 27 ^ 29 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 146) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 3080) + 1) ^ (7224 * q + 3080) ≡ 12 ^ 14 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 73) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 3080) + 1) ^ (2 * (7224 * q + 3080)) ≡ 12 ^ 28 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 146) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_3232 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 3232) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 3232)) ^ (2 * (7224 * q + 3232) + 1) ≡ 14 ^ 39 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 153) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 3232) ^ (2 * (7224 * q + 3232) + 1) ≡ 7 ^ 39 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 153) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 3232) + 1) ^ (7224 * q + 3232) ≡ 15 ^ 40 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 76) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 3232) + 1) ^ (2 * (7224 * q + 3232)) ≡ 15 ^ 38 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 153) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_4280 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 4280) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 4280)) ^ (2 * (7224 * q + 4280) + 1) ≡ 3 ^ 35 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 203) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 4280) ^ (2 * (7224 * q + 4280) + 1) ≡ 23 ^ 35 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 203) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 4280) + 1) ^ (7224 * q + 4280) ≡ 4 ^ 38 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 101) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 4280) + 1) ^ (2 * (7224 * q + 4280)) ≡ 4 ^ 34 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 203) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_5872 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 5872) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 5872)) ^ (2 * (7224 * q + 5872) + 1) ≡ 5 ^ 27 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 279) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 5872) ^ (2 * (7224 * q + 5872) + 1) ≡ 24 ^ 27 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 279) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 5872) + 1) ^ (7224 * q + 5872) ≡ 6 ^ 34 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 139) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 5872) + 1) ^ (2 * (7224 * q + 5872)) ≡ 6 ^ 26 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 279) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_6056 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 6056) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 6056)) ^ (2 * (7224 * q + 6056) + 1) ≡ 29 ^ 17 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 288) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 6056) ^ (2 * (7224 * q + 6056) + 1) ≡ 36 ^ 17 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 288) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 6056) + 1) ^ (7224 * q + 6056) ≡ 30 ^ 8 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 144) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 6056) + 1) ^ (2 * (7224 * q + 6056)) ≡ 30 ^ 16 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 288) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_6072 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 6072) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 6072)) ^ (2 * (7224 * q + 6072) + 1) ≡ 18 ^ 7 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 289) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 6072) ^ (2 * (7224 * q + 6072) + 1) ≡ 9 ^ 7 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 289) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 6072) + 1) ^ (7224 * q + 6072) ≡ 19 ^ 24 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 144) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 6072) + 1) ^ (2 * (7224 * q + 6072)) ≡ 19 ^ 6 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 289) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_6992 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 6992) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 6992)) ^ (2 * (7224 * q + 6992) + 1) ≡ 9 ^ 41 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 332) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 6992) ^ (2 * (7224 * q + 6992) + 1) ≡ 26 ^ 41 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 332) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 6992) + 1) ^ (7224 * q + 6992) ≡ 10 ^ 20 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 166) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 6992) + 1) ^ (2 * (7224 * q + 6992)) ≡ 10 ^ 40 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 332) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_43_7144 (q : ℕ) : 43 ∣ OMA.S_mo_299705.f (7224 * q + 7144) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7224 * q + 7144)) ^ (2 * (7224 * q + 7144) + 1) ≡ 12 ^ 9 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 340) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7224 * q + 7144) ^ (2 * (7224 * q + 7144) + 1) ≡ 6 ^ 9 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 340) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7224 * q + 7144) + 1) ^ (7224 * q + 7144) ≡ 13 ^ 4 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 172 * q + 170) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7224 * q + 7144) + 1) ^ (2 * (7224 * q + 7144)) ≡ 13 ^ 8 [MOD 43] := by
    apply OMA.R_mo_299705_R1.key (k := 344 * q + 340) 42
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_176 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 176) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 176)) ^ (2 * (8648 * q + 176) + 1) ≡ 23 ^ 31 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 7) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 176) ^ (2 * (8648 * q + 176) + 1) ≡ 35 ^ 31 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 7) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 176) + 1) ^ (8648 * q + 176) ≡ 24 ^ 38 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 3) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 176) + 1) ^ (2 * (8648 * q + 176)) ≡ 24 ^ 30 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 7) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_736 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 736) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 736)) ^ (2 * (8648 * q + 736) + 1) ≡ 15 ^ 1 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 32) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 736) ^ (2 * (8648 * q + 736) + 1) ≡ 31 ^ 1 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 32) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 736) + 1) ^ (8648 * q + 736) ≡ 16 ^ 0 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 16) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 736) + 1) ^ (2 * (8648 * q + 736)) ≡ 16 ^ 0 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 32) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_1912 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 1912) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 1912)) ^ (2 * (8648 * q + 1912) + 1) ≡ 17 ^ 7 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 83) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 1912) ^ (2 * (8648 * q + 1912) + 1) ≡ 32 ^ 7 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 83) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 1912) + 1) ^ (8648 * q + 1912) ≡ 18 ^ 26 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 41) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 1912) + 1) ^ (2 * (8648 * q + 1912)) ≡ 18 ^ 6 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 83) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_3000 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 3000) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 3000)) ^ (2 * (8648 * q + 3000) + 1) ≡ 31 ^ 21 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 130) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 3000) ^ (2 * (8648 * q + 3000) + 1) ≡ 39 ^ 21 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 130) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 3000) + 1) ^ (8648 * q + 3000) ≡ 32 ^ 10 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 65) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 3000) + 1) ^ (2 * (8648 * q + 3000)) ≡ 32 ^ 20 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 130) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_3408 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 3408) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 3408)) ^ (2 * (8648 * q + 3408) + 1) ≡ 1 ^ 9 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 148) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 3408) ^ (2 * (8648 * q + 3408) + 1) ≡ 24 ^ 9 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 148) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 3408) + 1) ^ (8648 * q + 3408) ≡ 2 ^ 4 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 74) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 3408) + 1) ^ (2 * (8648 * q + 3408)) ≡ 2 ^ 8 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 148) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_3648 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 3648) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 3648)) ^ (2 * (8648 * q + 3648) + 1) ≡ 11 ^ 29 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 158) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 3648) ^ (2 * (8648 * q + 3648) + 1) ≡ 29 ^ 29 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 158) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 3648) + 1) ^ (8648 * q + 3648) ≡ 12 ^ 14 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 79) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 3648) + 1) ^ (2 * (8648 * q + 3648)) ≡ 12 ^ 28 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 158) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_3800 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 3800) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 3800)) ^ (2 * (8648 * q + 3800) + 1) ≡ 33 ^ 11 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 165) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 3800) ^ (2 * (8648 * q + 3800) + 1) ≡ 40 ^ 11 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 165) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 3800) + 1) ^ (8648 * q + 3800) ≡ 34 ^ 28 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 82) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 3800) + 1) ^ (2 * (8648 * q + 3800)) ≡ 34 ^ 10 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 165) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_4848 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 4848) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 4848)) ^ (2 * (8648 * q + 4848) + 1) ≡ 14 ^ 37 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 210) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 4848) ^ (2 * (8648 * q + 4848) + 1) ≡ 7 ^ 37 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 210) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 4848) + 1) ^ (8648 * q + 4848) ≡ 15 ^ 18 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 105) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 4848) + 1) ^ (2 * (8648 * q + 4848)) ≡ 15 ^ 36 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 210) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_5072 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 5072) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 5072)) ^ (2 * (8648 * q + 5072) + 1) ≡ 39 ^ 25 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 220) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 5072) ^ (2 * (8648 * q + 5072) + 1) ≡ 43 ^ 25 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 220) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 5072) + 1) ^ (8648 * q + 5072) ≡ 40 ^ 12 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 110) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 5072) + 1) ^ (2 * (8648 * q + 5072)) ≡ 40 ^ 24 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 220) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_6136 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 6136) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 6136)) ^ (2 * (8648 * q + 6136) + 1) ≡ 5 ^ 37 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 266) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 6136) ^ (2 * (8648 * q + 6136) + 1) ≡ 26 ^ 37 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 266) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 6136) + 1) ^ (8648 * q + 6136) ≡ 6 ^ 18 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 133) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 6136) + 1) ^ (2 * (8648 * q + 6136)) ≡ 6 ^ 36 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 266) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_7232 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 7232) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 7232)) ^ (2 * (8648 * q + 7232) + 1) ≡ 35 ^ 21 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 314) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 7232) ^ (2 * (8648 * q + 7232) + 1) ≡ 41 ^ 21 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 314) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 7232) + 1) ^ (8648 * q + 7232) ≡ 36 ^ 10 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 157) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 7232) + 1) ^ (2 * (8648 * q + 7232)) ≡ 36 ^ 20 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 314) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_7328 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 7328) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 7328)) ^ (2 * (8648 * q + 7328) + 1) ≡ 39 ^ 29 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 318) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 7328) ^ (2 * (8648 * q + 7328) + 1) ≡ 43 ^ 29 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 318) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 7328) + 1) ^ (8648 * q + 7328) ≡ 40 ^ 14 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 159) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 7328) + 1) ^ (2 * (8648 * q + 7328)) ≡ 40 ^ 28 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 318) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_7920 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 7920) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 7920)) ^ (2 * (8648 * q + 7920) + 1) ≡ 1 ^ 17 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 344) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 7920) ^ (2 * (8648 * q + 7920) + 1) ≡ 24 ^ 17 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 344) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 7920) + 1) ^ (8648 * q + 7920) ≡ 2 ^ 8 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 172) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 7920) + 1) ^ (2 * (8648 * q + 7920)) ≡ 2 ^ 16 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 344) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8192 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8192) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8192)) ^ (2 * (8648 * q + 8192) + 1) ≡ 28 ^ 9 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8192) ^ (2 * (8648 * q + 8192) + 1) ≡ 14 ^ 9 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8192) + 1) ^ (8648 * q + 8192) ≡ 29 ^ 4 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 178) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8192) + 1) ^ (2 * (8648 * q + 8192)) ≡ 29 ^ 8 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8208 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8208) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8208)) ^ (2 * (8648 * q + 8208) + 1) ≡ 13 ^ 41 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8208) ^ (2 * (8648 * q + 8208) + 1) ≡ 30 ^ 41 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8208) + 1) ^ (8648 * q + 8208) ≡ 14 ^ 20 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 178) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8208) + 1) ^ (2 * (8648 * q + 8208)) ≡ 14 ^ 40 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 356) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8288 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8288) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8288)) ^ (2 * (8648 * q + 8288) + 1) ≡ 32 ^ 17 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 360) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8288) ^ (2 * (8648 * q + 8288) + 1) ≡ 16 ^ 17 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 360) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8288) + 1) ^ (8648 * q + 8288) ≡ 33 ^ 8 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 180) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8288) + 1) ^ (2 * (8648 * q + 8288)) ≡ 33 ^ 16 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 360) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8456 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8456) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8456)) ^ (2 * (8648 * q + 8456) + 1) ≡ 39 ^ 31 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 367) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8456) ^ (2 * (8648 * q + 8456) + 1) ≡ 43 ^ 31 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 367) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8456) + 1) ^ (8648 * q + 8456) ≡ 40 ^ 38 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 183) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8456) + 1) ^ (2 * (8648 * q + 8456)) ≡ 40 ^ 30 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 367) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8480 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8480) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8480)) ^ (2 * (8648 * q + 8480) + 1) ≡ 40 ^ 33 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 368) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8480) ^ (2 * (8648 * q + 8480) + 1) ≡ 20 ^ 33 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 368) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8480) + 1) ^ (8648 * q + 8480) ≡ 41 ^ 16 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 184) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8480) + 1) ^ (2 * (8648 * q + 8480)) ≡ 41 ^ 32 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 368) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_47_8488 (q : ℕ) : 47 ∣ OMA.S_mo_299705.f (8648 * q + 8488) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (8648 * q + 8488)) ^ (2 * (8648 * q + 8488) + 1) ≡ 9 ^ 3 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 369) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (8648 * q + 8488) ^ (2 * (8648 * q + 8488) + 1) ≡ 28 ^ 3 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 369) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (8648 * q + 8488) + 1) ^ (8648 * q + 8488) ≡ 10 ^ 24 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 188 * q + 184) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (8648 * q + 8488) + 1) ^ (2 * (8648 * q + 8488)) ≡ 10 ^ 2 [MOD 47] := by
    apply OMA.R_mo_299705_R1.key (k := 376 * q + 369) 46
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_144 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 144) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 144)) ^ (2 * (5512 * q + 144) + 1) ≡ 23 ^ 29 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 5) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 144) ^ (2 * (5512 * q + 144) + 1) ≡ 38 ^ 29 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 5) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 144) + 1) ^ (5512 * q + 144) ≡ 24 ^ 40 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 2) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 144) + 1) ^ (2 * (5512 * q + 144)) ≡ 24 ^ 28 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 5) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_640 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 640) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 640)) ^ (2 * (5512 * q + 640) + 1) ≡ 8 ^ 33 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 24) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 640) ^ (2 * (5512 * q + 640) + 1) ≡ 4 ^ 33 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 24) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 640) + 1) ^ (5512 * q + 640) ≡ 9 ^ 16 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 12) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 640) + 1) ^ (2 * (5512 * q + 640)) ≡ 9 ^ 32 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 24) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_936 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 936) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 936)) ^ (2 * (5512 * q + 936) + 1) ≡ 17 ^ 1 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 936) ^ (2 * (5512 * q + 936) + 1) ≡ 35 ^ 1 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 936) + 1) ^ (5512 * q + 936) ≡ 18 ^ 0 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 18) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 936) + 1) ^ (2 * (5512 * q + 936)) ≡ 18 ^ 0 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_960 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 960) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 960)) ^ (2 * (5512 * q + 960) + 1) ≡ 12 ^ 49 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 960) ^ (2 * (5512 * q + 960) + 1) ≡ 6 ^ 49 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 960) + 1) ^ (5512 * q + 960) ≡ 13 ^ 24 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 18) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 960) + 1) ^ (2 * (5512 * q + 960)) ≡ 13 ^ 48 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_1024 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 1024) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 1024)) ^ (2 * (5512 * q + 1024) + 1) ≡ 34 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 39) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 1024) ^ (2 * (5512 * q + 1024) + 1) ≡ 17 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 39) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 1024) + 1) ^ (5512 * q + 1024) ≡ 35 ^ 36 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 19) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 1024) + 1) ^ (2 * (5512 * q + 1024)) ≡ 35 ^ 20 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 39) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_1056 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 1056) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 1056)) ^ (2 * (5512 * q + 1056) + 1) ≡ 45 ^ 33 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 40) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 1056) ^ (2 * (5512 * q + 1056) + 1) ≡ 49 ^ 33 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 40) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 1056) + 1) ^ (5512 * q + 1056) ≡ 46 ^ 16 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 20) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 1056) + 1) ^ (2 * (5512 * q + 1056)) ≡ 46 ^ 32 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 40) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_1136 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 1136) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 1136)) ^ (2 * (5512 * q + 1136) + 1) ≡ 46 ^ 37 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 43) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 1136) ^ (2 * (5512 * q + 1136) + 1) ≡ 23 ^ 37 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 43) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 1136) + 1) ^ (5512 * q + 1136) ≡ 47 ^ 44 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 21) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 1136) + 1) ^ (2 * (5512 * q + 1136)) ≡ 47 ^ 36 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 43) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_1912 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 1912) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 1912)) ^ (2 * (5512 * q + 1912) + 1) ≡ 8 ^ 29 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 73) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 1912) ^ (2 * (5512 * q + 1912) + 1) ≡ 4 ^ 29 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 73) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 1912) + 1) ^ (5512 * q + 1912) ≡ 9 ^ 40 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 36) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 1912) + 1) ^ (2 * (5512 * q + 1912)) ≡ 9 ^ 28 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 73) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_2272 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 2272) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 2272)) ^ (2 * (5512 * q + 2272) + 1) ≡ 39 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 87) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 2272) ^ (2 * (5512 * q + 2272) + 1) ≡ 46 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 87) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 2272) + 1) ^ (5512 * q + 2272) ≡ 40 ^ 36 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 43) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 2272) + 1) ^ (2 * (5512 * q + 2272)) ≡ 40 ^ 20 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 87) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_2472 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 2472) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 2472)) ^ (2 * (5512 * q + 2472) + 1) ≡ 15 ^ 5 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 95) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 2472) ^ (2 * (5512 * q + 2472) + 1) ≡ 34 ^ 5 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 95) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 2472) + 1) ^ (5512 * q + 2472) ≡ 16 ^ 28 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 47) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 2472) + 1) ^ (2 * (5512 * q + 2472)) ≡ 16 ^ 4 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 95) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_2760 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 2760) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 2760)) ^ (2 * (5512 * q + 2760) + 1) ≡ 8 ^ 9 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 106) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 2760) ^ (2 * (5512 * q + 2760) + 1) ≡ 4 ^ 9 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 106) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 2760) + 1) ^ (5512 * q + 2760) ≡ 9 ^ 4 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 53) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 2760) + 1) ^ (2 * (5512 * q + 2760)) ≡ 9 ^ 8 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 106) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_3000 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 3000) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 3000)) ^ (2 * (5512 * q + 3000) + 1) ≡ 11 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 115) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 3000) ^ (2 * (5512 * q + 3000) + 1) ≡ 32 ^ 21 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 115) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 3000) + 1) ^ (5512 * q + 3000) ≡ 12 ^ 36 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 57) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 3000) + 1) ^ (2 * (5512 * q + 3000)) ≡ 12 ^ 20 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 115) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_3856 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 3856) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 3856)) ^ (2 * (5512 * q + 3856) + 1) ≡ 27 ^ 17 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 148) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 3856) ^ (2 * (5512 * q + 3856) + 1) ≡ 40 ^ 17 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 148) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 3856) + 1) ^ (5512 * q + 3856) ≡ 28 ^ 8 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 74) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 3856) + 1) ^ (2 * (5512 * q + 3856)) ≡ 28 ^ 16 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 148) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_3928 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 3928) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 3928)) ^ (2 * (5512 * q + 3928) + 1) ≡ 12 ^ 5 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 151) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 3928) ^ (2 * (5512 * q + 3928) + 1) ≡ 6 ^ 5 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 151) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 3928) + 1) ^ (5512 * q + 3928) ≡ 13 ^ 28 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 75) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 3928) + 1) ^ (2 * (5512 * q + 3928)) ≡ 13 ^ 4 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 151) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_4312 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 4312) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 4312)) ^ (2 * (5512 * q + 4312) + 1) ≡ 38 ^ 45 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 165) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 4312) ^ (2 * (5512 * q + 4312) + 1) ≡ 19 ^ 45 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 165) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 4312) + 1) ^ (5512 * q + 4312) ≡ 39 ^ 48 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 82) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 4312) + 1) ^ (2 * (5512 * q + 4312)) ≡ 39 ^ 44 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 165) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_4400 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 4400) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 4400)) ^ (2 * (5512 * q + 4400) + 1) ≡ 2 ^ 13 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 169) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 4400) ^ (2 * (5512 * q + 4400) + 1) ≡ 1 ^ 13 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 169) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 4400) + 1) ^ (5512 * q + 4400) ≡ 3 ^ 32 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 84) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 4400) + 1) ^ (2 * (5512 * q + 4400)) ≡ 3 ^ 12 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 169) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_53_4704 (q : ℕ) : 53 ∣ OMA.S_mo_299705.f (5512 * q + 4704) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (5512 * q + 4704)) ^ (2 * (5512 * q + 4704) + 1) ≡ 27 ^ 49 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 180) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (5512 * q + 4704) ^ (2 * (5512 * q + 4704) + 1) ≡ 40 ^ 49 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 180) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (5512 * q + 4704) + 1) ^ (5512 * q + 4704) ≡ 28 ^ 24 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 106 * q + 90) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (5512 * q + 4704) + 1) ^ (2 * (5512 * q + 4704)) ≡ 28 ^ 48 [MOD 53] := by
    apply OMA.R_mo_299705_R1.key (k := 212 * q + 180) 52
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_224 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 224) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 224)) ^ (2 * (13688 * q + 224) + 1) ≡ 35 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 7) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 224) ^ (2 * (13688 * q + 224) + 1) ≡ 47 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 7) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 224) + 1) ^ (13688 * q + 224) ≡ 36 ^ 50 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 3) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 224) + 1) ^ (2 * (13688 * q + 224)) ≡ 36 ^ 42 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 7) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_368 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 368) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 368)) ^ (2 * (13688 * q + 368) + 1) ≡ 28 ^ 41 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 12) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 368) ^ (2 * (13688 * q + 368) + 1) ≡ 14 ^ 41 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 12) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 368) + 1) ^ (13688 * q + 368) ≡ 29 ^ 20 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 6) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 368) + 1) ^ (2 * (13688 * q + 368)) ≡ 29 ^ 40 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 12) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_1160 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 1160) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 1160)) ^ (2 * (13688 * q + 1160) + 1) ≡ 19 ^ 1 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 40) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 1160) ^ (2 * (13688 * q + 1160) + 1) ≡ 39 ^ 1 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 40) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 1160) + 1) ^ (13688 * q + 1160) ≡ 20 ^ 0 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 20) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 1160) + 1) ^ (2 * (13688 * q + 1160)) ≡ 20 ^ 0 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 40) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_1328 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 1328) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 1328)) ^ (2 * (13688 * q + 1328) + 1) ≡ 1 ^ 47 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 45) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 1328) ^ (2 * (13688 * q + 1328) + 1) ≡ 30 ^ 47 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 45) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 1328) + 1) ^ (13688 * q + 1328) ≡ 2 ^ 52 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 22) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 1328) + 1) ^ (2 * (13688 * q + 1328)) ≡ 2 ^ 46 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 45) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_1432 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 1432) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 1432)) ^ (2 * (13688 * q + 1432) + 1) ≡ 32 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 49) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 1432) ^ (2 * (13688 * q + 1432) + 1) ≡ 16 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 49) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 1432) + 1) ^ (13688 * q + 1432) ≡ 33 ^ 40 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 24) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 1432) + 1) ^ (2 * (13688 * q + 1432)) ≡ 33 ^ 22 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 49) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_1616 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 1616) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 1616)) ^ (2 * (13688 * q + 1616) + 1) ≡ 46 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 55) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 1616) ^ (2 * (13688 * q + 1616) + 1) ≡ 23 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 55) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 1616) + 1) ^ (13688 * q + 1616) ≡ 47 ^ 50 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 27) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 1616) + 1) ^ (2 * (13688 * q + 1616)) ≡ 47 ^ 42 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 55) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_1880 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 1880) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 1880)) ^ (2 * (13688 * q + 1880) + 1) ≡ 43 ^ 49 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 64) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 1880) ^ (2 * (13688 * q + 1880) + 1) ≡ 51 ^ 49 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 64) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 1880) + 1) ^ (13688 * q + 1880) ≡ 44 ^ 24 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 32) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 1880) + 1) ^ (2 * (13688 * q + 1880)) ≡ 44 ^ 48 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 64) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_3056 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 3056) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 3056)) ^ (2 * (13688 * q + 3056) + 1) ≡ 35 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 105) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 3056) ^ (2 * (13688 * q + 3056) + 1) ≡ 47 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 105) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 3056) + 1) ^ (13688 * q + 3056) ≡ 36 ^ 40 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 52) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 3056) + 1) ^ (2 * (13688 * q + 3056)) ≡ 36 ^ 22 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 105) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_3832 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 3832) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 3832)) ^ (2 * (13688 * q + 3832) + 1) ≡ 53 ^ 9 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 132) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 3832) ^ (2 * (13688 * q + 3832) + 1) ≡ 56 ^ 9 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 132) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 3832) + 1) ^ (13688 * q + 3832) ≡ 54 ^ 4 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 66) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 3832) + 1) ^ (2 * (13688 * q + 3832)) ≡ 54 ^ 8 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 132) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_3968 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 3968) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 3968)) ^ (2 * (13688 * q + 3968) + 1) ≡ 30 ^ 49 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 136) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 3968) ^ (2 * (13688 * q + 3968) + 1) ≡ 15 ^ 49 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 136) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 3968) + 1) ^ (13688 * q + 3968) ≡ 31 ^ 24 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 68) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 3968) + 1) ^ (2 * (13688 * q + 3968)) ≡ 31 ^ 48 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 136) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_6536 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 6536) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 6536)) ^ (2 * (13688 * q + 6536) + 1) ≡ 33 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 6536) ^ (2 * (13688 * q + 6536) + 1) ≡ 46 ^ 23 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 6536) + 1) ^ (13688 * q + 6536) ≡ 34 ^ 40 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 112) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 6536) + 1) ^ (2 * (13688 * q + 6536)) ≡ 34 ^ 22 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_6552 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 6552) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 6552)) ^ (2 * (13688 * q + 6552) + 1) ≡ 6 ^ 55 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 6552) ^ (2 * (13688 * q + 6552) + 1) ≡ 3 ^ 55 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 6552) + 1) ^ (13688 * q + 6552) ≡ 7 ^ 56 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 112) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 6552) + 1) ^ (2 * (13688 * q + 6552)) ≡ 7 ^ 54 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 225) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_7984 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 7984) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 7984)) ^ (2 * (13688 * q + 7984) + 1) ≡ 38 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 275) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 7984) ^ (2 * (13688 * q + 7984) + 1) ≡ 19 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 275) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 7984) + 1) ^ (13688 * q + 7984) ≡ 39 ^ 38 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 137) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 7984) + 1) ^ (2 * (13688 * q + 7984)) ≡ 39 ^ 18 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 275) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_8456 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 8456) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 8456)) ^ (2 * (13688 * q + 8456) + 1) ≡ 38 ^ 35 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 291) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 8456) ^ (2 * (13688 * q + 8456) + 1) ≡ 19 ^ 35 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 291) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 8456) + 1) ^ (13688 * q + 8456) ≡ 39 ^ 46 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 145) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 8456) + 1) ^ (2 * (13688 * q + 8456)) ≡ 39 ^ 34 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 291) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_8600 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 8600) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 8600)) ^ (2 * (13688 * q + 8600) + 1) ≡ 31 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 296) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 8600) ^ (2 * (13688 * q + 8600) + 1) ≡ 45 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 296) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 8600) + 1) ^ (13688 * q + 8600) ≡ 32 ^ 16 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 148) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 8600) + 1) ^ (2 * (13688 * q + 8600)) ≡ 32 ^ 32 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 296) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_9136 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 9136) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 9136)) ^ (2 * (13688 * q + 9136) + 1) ≡ 41 ^ 3 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 315) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 9136) ^ (2 * (13688 * q + 9136) + 1) ≡ 50 ^ 3 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 315) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 9136) + 1) ^ (13688 * q + 9136) ≡ 42 ^ 30 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 157) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 9136) + 1) ^ (2 * (13688 * q + 9136)) ≡ 42 ^ 2 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 315) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_9296 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 9296) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 9296)) ^ (2 * (13688 * q + 9296) + 1) ≡ 7 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 320) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 9296) ^ (2 * (13688 * q + 9296) + 1) ≡ 33 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 320) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 9296) + 1) ^ (13688 * q + 9296) ≡ 8 ^ 16 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 160) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 9296) + 1) ^ (2 * (13688 * q + 9296)) ≡ 8 ^ 32 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 320) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_9792 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 9792) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 9792)) ^ (2 * (13688 * q + 9792) + 1) ≡ 55 ^ 39 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 337) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 9792) ^ (2 * (13688 * q + 9792) + 1) ≡ 57 ^ 39 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 337) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 9792) + 1) ^ (13688 * q + 9792) ≡ 56 ^ 48 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 168) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 9792) + 1) ^ (2 * (13688 * q + 9792)) ≡ 56 ^ 38 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 337) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_10488 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 10488) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 10488)) ^ (2 * (13688 * q + 10488) + 1) ≡ 31 ^ 39 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 361) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 10488) ^ (2 * (13688 * q + 10488) + 1) ≡ 45 ^ 39 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 361) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 10488) + 1) ^ (13688 * q + 10488) ≡ 32 ^ 48 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 180) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 10488) + 1) ^ (2 * (13688 * q + 10488)) ≡ 32 ^ 38 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 361) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_10536 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 10536) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 10536)) ^ (2 * (13688 * q + 10536) + 1) ≡ 9 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 363) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 10536) ^ (2 * (13688 * q + 10536) + 1) ≡ 34 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 363) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 10536) + 1) ^ (13688 * q + 10536) ≡ 10 ^ 38 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 181) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 10536) + 1) ^ (2 * (13688 * q + 10536)) ≡ 10 ^ 18 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 363) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_10968 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 10968) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 10968)) ^ (2 * (13688 * q + 10968) + 1) ≡ 47 ^ 13 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 378) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 10968) ^ (2 * (13688 * q + 10968) + 1) ≡ 53 ^ 13 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 378) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 10968) + 1) ^ (13688 * q + 10968) ≡ 48 ^ 6 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 189) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 10968) + 1) ^ (2 * (13688 * q + 10968)) ≡ 48 ^ 12 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 378) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_11104 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 11104) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 11104)) ^ (2 * (13688 * q + 11104) + 1) ≡ 24 ^ 53 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 382) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 11104) ^ (2 * (13688 * q + 11104) + 1) ≡ 12 ^ 53 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 382) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 11104) + 1) ^ (13688 * q + 11104) ≡ 25 ^ 26 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 191) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 11104) + 1) ^ (2 * (13688 * q + 11104)) ≡ 25 ^ 52 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 382) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_11384 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 11384) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 11384)) ^ (2 * (13688 * q + 11384) + 1) ≡ 53 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 392) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 11384) ^ (2 * (13688 * q + 11384) + 1) ≡ 56 ^ 33 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 392) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 11384) + 1) ^ (13688 * q + 11384) ≡ 54 ^ 16 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 196) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 11384) + 1) ^ (2 * (13688 * q + 11384)) ≡ 54 ^ 32 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 392) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_11456 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 11456) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 11456)) ^ (2 * (13688 * q + 11456) + 1) ≡ 20 ^ 3 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 395) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 11456) ^ (2 * (13688 * q + 11456) + 1) ≡ 10 ^ 3 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 395) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 11456) + 1) ^ (13688 * q + 11456) ≡ 21 ^ 30 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 197) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 11456) + 1) ^ (2 * (13688 * q + 11456)) ≡ 21 ^ 2 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 395) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_11904 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 11904) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 11904)) ^ (2 * (13688 * q + 11904) + 1) ≡ 31 ^ 29 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 410) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 11904) ^ (2 * (13688 * q + 11904) + 1) ≡ 45 ^ 29 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 410) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 11904) + 1) ^ (13688 * q + 11904) ≡ 32 ^ 14 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 205) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 11904) + 1) ^ (2 * (13688 * q + 11904)) ≡ 32 ^ 28 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 410) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_12056 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 12056) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 12056)) ^ (2 * (13688 * q + 12056) + 1) ≡ 40 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 415) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 12056) ^ (2 * (13688 * q + 12056) + 1) ≡ 20 ^ 43 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 415) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 12056) + 1) ^ (13688 * q + 12056) ≡ 41 ^ 50 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 207) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 12056) + 1) ^ (2 * (13688 * q + 12056)) ≡ 41 ^ 42 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 415) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_12672 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 12672) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 12672)) ^ (2 * (13688 * q + 12672) + 1) ≡ 33 ^ 57 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 436) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 12672) ^ (2 * (13688 * q + 12672) + 1) ≡ 46 ^ 57 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 436) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 12672) + 1) ^ (13688 * q + 12672) ≡ 34 ^ 28 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 218) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 12672) + 1) ^ (2 * (13688 * q + 12672)) ≡ 34 ^ 56 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 436) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_12856 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 12856) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 12856)) ^ (2 * (13688 * q + 12856) + 1) ≡ 47 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 443) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 12856) ^ (2 * (13688 * q + 12856) + 1) ≡ 53 ^ 19 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 443) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 12856) + 1) ^ (13688 * q + 12856) ≡ 48 ^ 38 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 221) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 12856) + 1) ^ (2 * (13688 * q + 12856)) ≡ 48 ^ 18 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 443) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_12952 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 12952) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 12952)) ^ (2 * (13688 * q + 12952) + 1) ≡ 3 ^ 37 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 446) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 12952) ^ (2 * (13688 * q + 12952) + 1) ≡ 31 ^ 37 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 446) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 12952) + 1) ^ (13688 * q + 12952) ≡ 4 ^ 18 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 223) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 12952) + 1) ^ (2 * (13688 * q + 12952)) ≡ 4 ^ 36 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 446) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_12968 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 12968) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 12968)) ^ (2 * (13688 * q + 12968) + 1) ≡ 35 ^ 11 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 447) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 12968) ^ (2 * (13688 * q + 12968) + 1) ≡ 47 ^ 11 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 447) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 12968) + 1) ^ (13688 * q + 12968) ≡ 36 ^ 34 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 223) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 12968) + 1) ^ (2 * (13688 * q + 12968)) ≡ 36 ^ 10 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 447) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_59_13232 (q : ℕ) : 59 ∣ OMA.S_mo_299705.f (13688 * q + 13232) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (13688 * q + 13232)) ^ (2 * (13688 * q + 13232) + 1) ≡ 32 ^ 17 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 456) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (13688 * q + 13232) ^ (2 * (13688 * q + 13232) + 1) ≡ 16 ^ 17 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 456) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (13688 * q + 13232) + 1) ^ (13688 * q + 13232) ≡ 33 ^ 8 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 236 * q + 228) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (13688 * q + 13232) + 1) ^ (2 * (13688 * q + 13232)) ≡ 33 ^ 16 [MOD 59] := by
    apply OMA.R_mo_299705_R1.key (k := 472 * q + 456) 58
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_208 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 208) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 208)) ^ (2 * (7320 * q + 208) + 1) ≡ 50 ^ 57 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 6) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 208) ^ (2 * (7320 * q + 208) + 1) ≡ 25 ^ 57 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 6) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 208) + 1) ^ (7320 * q + 208) ≡ 51 ^ 28 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 3) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 208) + 1) ^ (2 * (7320 * q + 208)) ≡ 51 ^ 56 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 6) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_1696 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 1696) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 1696)) ^ (2 * (7320 * q + 1696) + 1) ≡ 37 ^ 33 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 56) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 1696) ^ (2 * (7320 * q + 1696) + 1) ≡ 49 ^ 33 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 56) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 1696) + 1) ^ (7320 * q + 1696) ≡ 38 ^ 16 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 28) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 1696) + 1) ^ (2 * (7320 * q + 1696)) ≡ 38 ^ 32 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 56) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_1728 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 1728) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 1728)) ^ (2 * (7320 * q + 1728) + 1) ≡ 40 ^ 37 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 57) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 1728) ^ (2 * (7320 * q + 1728) + 1) ≡ 20 ^ 37 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 57) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 1728) + 1) ^ (7320 * q + 1728) ≡ 41 ^ 48 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 28) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 1728) + 1) ^ (2 * (7320 * q + 1728)) ≡ 41 ^ 36 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 57) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_2200 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 2200) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 2200)) ^ (2 * (7320 * q + 2200) + 1) ≡ 8 ^ 21 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 73) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 2200) ^ (2 * (7320 * q + 2200) + 1) ≡ 4 ^ 21 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 73) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 2200) + 1) ^ (7320 * q + 2200) ≡ 9 ^ 40 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 36) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 2200) + 1) ^ (2 * (7320 * q + 2200)) ≡ 9 ^ 20 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 73) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_2456 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 2456) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 2456)) ^ (2 * (7320 * q + 2456) + 1) ≡ 32 ^ 53 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 81) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 2456) ^ (2 * (7320 * q + 2456) + 1) ≡ 16 ^ 53 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 81) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 2456) + 1) ^ (7320 * q + 2456) ≡ 33 ^ 56 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 40) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 2456) + 1) ^ (2 * (7320 * q + 2456)) ≡ 33 ^ 52 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 81) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_3576 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 3576) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 3576)) ^ (2 * (7320 * q + 3576) + 1) ≡ 15 ^ 13 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 119) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 3576) ^ (2 * (7320 * q + 3576) + 1) ≡ 38 ^ 13 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 119) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 3576) + 1) ^ (7320 * q + 3576) ≡ 16 ^ 36 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 59) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 3576) + 1) ^ (2 * (7320 * q + 3576)) ≡ 16 ^ 12 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 119) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_3816 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 3816) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 3816)) ^ (2 * (7320 * q + 3816) + 1) ≡ 7 ^ 13 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 127) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 3816) ^ (2 * (7320 * q + 3816) + 1) ≡ 34 ^ 13 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 127) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 3816) + 1) ^ (7320 * q + 3816) ≡ 8 ^ 36 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 63) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 3816) + 1) ^ (2 * (7320 * q + 3816)) ≡ 8 ^ 12 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 127) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_5064 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 5064) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 5064)) ^ (2 * (7320 * q + 5064) + 1) ≡ 2 ^ 49 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 168) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 5064) ^ (2 * (7320 * q + 5064) + 1) ≡ 1 ^ 49 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 168) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 5064) + 1) ^ (7320 * q + 5064) ≡ 3 ^ 24 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 84) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 5064) + 1) ^ (2 * (7320 * q + 5064)) ≡ 3 ^ 48 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 168) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_5552 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 5552) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 5552)) ^ (2 * (7320 * q + 5552) + 1) ≡ 2 ^ 5 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 185) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 5552) ^ (2 * (7320 * q + 5552) + 1) ≡ 1 ^ 5 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 185) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 5552) + 1) ^ (7320 * q + 5552) ≡ 3 ^ 32 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 92) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 5552) + 1) ^ (2 * (7320 * q + 5552)) ≡ 3 ^ 4 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 185) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_5800 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 5800) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 5800)) ^ (2 * (7320 * q + 5800) + 1) ≡ 10 ^ 21 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 193) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 5800) ^ (2 * (7320 * q + 5800) + 1) ≡ 5 ^ 21 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 193) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 5800) + 1) ^ (7320 * q + 5800) ≡ 11 ^ 40 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 96) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 5800) + 1) ^ (2 * (7320 * q + 5800)) ≡ 11 ^ 20 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 193) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_6120 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 6120) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 6120)) ^ (2 * (7320 * q + 6120) + 1) ≡ 40 ^ 1 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 204) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 6120) ^ (2 * (7320 * q + 6120) + 1) ≡ 20 ^ 1 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 204) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 6120) + 1) ^ (7320 * q + 6120) ≡ 41 ^ 0 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 102) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 6120) + 1) ^ (2 * (7320 * q + 6120)) ≡ 41 ^ 0 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 204) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem kill_61_7040 (q : ℕ) : 61 ∣ OMA.S_mo_299705.f (7320 * q + 7040) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (7320 * q + 7040)) ^ (2 * (7320 * q + 7040) + 1) ≡ 50 ^ 41 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 234) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (7320 * q + 7040) ^ (2 * (7320 * q + 7040) + 1) ≡ 25 ^ 41 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 234) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (7320 * q + 7040) + 1) ^ (7320 * q + 7040) ≡ 51 ^ 20 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 122 * q + 117) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (7320 * q + 7040) + 1) ^ (2 * (7320 * q + 7040)) ≡ 51 ^ 40 [MOD 61] := by
    apply OMA.R_mo_299705_R1.key (k := 244 * q + 234) 60
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem main : H1 → H2 → OMA.R_mo_299705_R1_H1_R1.H1 := by
  intro h1 h2 m hm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  by_cases c19 : m % 1368 ∈ ([352, 368, 384, 576, 744, 752, 1176, 1336] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c19
    rcases c19 with h|h|h|h|h|h|h|h
    · have hd := kill_19_352 (m / 1368)
      rw [show 1368 * (m / 1368) + 352 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_368 (m / 1368)
      rw [show 1368 * (m / 1368) + 368 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_384 (m / 1368)
      rw [show 1368 * (m / 1368) + 384 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_576 (m / 1368)
      rw [show 1368 * (m / 1368) + 576 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_744 (m / 1368)
      rw [show 1368 * (m / 1368) + 744 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_752 (m / 1368)
      rw [show 1368 * (m / 1368) + 752 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_1176 (m / 1368)
      rw [show 1368 * (m / 1368) + 1176 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_19_1336 (m / 1368)
      rw [show 1368 * (m / 1368) + 1336 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c23 : m % 2024 ∈ ([40, 176, 248, 944, 1128, 1168, 1616, 1664] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c23
    rcases c23 with h|h|h|h|h|h|h|h
    · have hd := kill_23_40 (m / 2024)
      rw [show 2024 * (m / 2024) + 40 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_176 (m / 2024)
      rw [show 2024 * (m / 2024) + 176 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_248 (m / 2024)
      rw [show 2024 * (m / 2024) + 248 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_944 (m / 2024)
      rw [show 2024 * (m / 2024) + 944 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_1128 (m / 2024)
      rw [show 2024 * (m / 2024) + 1128 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_1168 (m / 2024)
      rw [show 2024 * (m / 2024) + 1168 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_1616 (m / 2024)
      rw [show 2024 * (m / 2024) + 1616 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_23_1664 (m / 2024)
      rw [show 2024 * (m / 2024) + 1664 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c29 : m % 1624 ∈ ([24, 280, 432, 664, 680, 1296, 1576] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c29
    rcases c29 with h|h|h|h|h|h|h
    · have hd := kill_29_24 (m / 1624)
      rw [show 1624 * (m / 1624) + 24 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_280 (m / 1624)
      rw [show 1624 * (m / 1624) + 280 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_432 (m / 1624)
      rw [show 1624 * (m / 1624) + 432 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_664 (m / 1624)
      rw [show 1624 * (m / 1624) + 664 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_680 (m / 1624)
      rw [show 1624 * (m / 1624) + 680 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_1296 (m / 1624)
      rw [show 1624 * (m / 1624) + 1296 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_29_1576 (m / 1624)
      rw [show 1624 * (m / 1624) + 1576 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c31 : m % 3720 ∈ ([24, 56, 368, 488, 952, 1072, 1152, 1168, 1184, 1552, 1560, 1624, 1728, 2416, 2456, 2632, 2792, 2840, 2968, 3544, 3608] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c31
    rcases c31 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_31_24 (m / 3720)
      rw [show 3720 * (m / 3720) + 24 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_56 (m / 3720)
      rw [show 3720 * (m / 3720) + 56 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_368 (m / 3720)
      rw [show 3720 * (m / 3720) + 368 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_488 (m / 3720)
      rw [show 3720 * (m / 3720) + 488 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_952 (m / 3720)
      rw [show 3720 * (m / 3720) + 952 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1072 (m / 3720)
      rw [show 3720 * (m / 3720) + 1072 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1152 (m / 3720)
      rw [show 3720 * (m / 3720) + 1152 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1168 (m / 3720)
      rw [show 3720 * (m / 3720) + 1168 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1184 (m / 3720)
      rw [show 3720 * (m / 3720) + 1184 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1552 (m / 3720)
      rw [show 3720 * (m / 3720) + 1552 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1560 (m / 3720)
      rw [show 3720 * (m / 3720) + 1560 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1624 (m / 3720)
      rw [show 3720 * (m / 3720) + 1624 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_1728 (m / 3720)
      rw [show 3720 * (m / 3720) + 1728 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2416 (m / 3720)
      rw [show 3720 * (m / 3720) + 2416 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2456 (m / 3720)
      rw [show 3720 * (m / 3720) + 2456 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2632 (m / 3720)
      rw [show 3720 * (m / 3720) + 2632 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2792 (m / 3720)
      rw [show 3720 * (m / 3720) + 2792 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2840 (m / 3720)
      rw [show 3720 * (m / 3720) + 2840 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_2968 (m / 3720)
      rw [show 3720 * (m / 3720) + 2968 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_3544 (m / 3720)
      rw [show 3720 * (m / 3720) + 3544 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_31_3608 (m / 3720)
      rw [show 3720 * (m / 3720) + 3608 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c37 : m % 2664 ∈ ([560, 904, 1472, 1792, 1968, 2048, 2232, 2480] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c37
    rcases c37 with h|h|h|h|h|h|h|h
    · have hd := kill_37_560 (m / 2664)
      rw [show 2664 * (m / 2664) + 560 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_904 (m / 2664)
      rw [show 2664 * (m / 2664) + 904 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_1472 (m / 2664)
      rw [show 2664 * (m / 2664) + 1472 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_1792 (m / 2664)
      rw [show 2664 * (m / 2664) + 1792 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_1968 (m / 2664)
      rw [show 2664 * (m / 2664) + 1968 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_2048 (m / 2664)
      rw [show 2664 * (m / 2664) + 2048 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_2232 (m / 2664)
      rw [show 2664 * (m / 2664) + 2232 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_37_2480 (m / 2664)
      rw [show 2664 * (m / 2664) + 2480 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c41 : m % 1640 ∈ ([296, 560, 1016, 1416] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c41
    rcases c41 with h|h|h|h
    · have hd := kill_41_296 (m / 1640)
      rw [show 1640 * (m / 1640) + 296 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_41_560 (m / 1640)
      rw [show 1640 * (m / 1640) + 560 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_41_1016 (m / 1640)
      rw [show 1640 * (m / 1640) + 1016 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_41_1416 (m / 1640)
      rw [show 1640 * (m / 1640) + 1416 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c43 : m % 7224 ∈ ([512, 1672, 2256, 2272, 3024, 3080, 3232, 4280, 5872, 6056, 6072, 6992, 7144] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c43
    rcases c43 with h|h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_43_512 (m / 7224)
      rw [show 7224 * (m / 7224) + 512 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_1672 (m / 7224)
      rw [show 7224 * (m / 7224) + 1672 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_2256 (m / 7224)
      rw [show 7224 * (m / 7224) + 2256 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_2272 (m / 7224)
      rw [show 7224 * (m / 7224) + 2272 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_3024 (m / 7224)
      rw [show 7224 * (m / 7224) + 3024 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_3080 (m / 7224)
      rw [show 7224 * (m / 7224) + 3080 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_3232 (m / 7224)
      rw [show 7224 * (m / 7224) + 3232 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_4280 (m / 7224)
      rw [show 7224 * (m / 7224) + 4280 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_5872 (m / 7224)
      rw [show 7224 * (m / 7224) + 5872 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_6056 (m / 7224)
      rw [show 7224 * (m / 7224) + 6056 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_6072 (m / 7224)
      rw [show 7224 * (m / 7224) + 6072 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_6992 (m / 7224)
      rw [show 7224 * (m / 7224) + 6992 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_43_7144 (m / 7224)
      rw [show 7224 * (m / 7224) + 7144 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c47 : m % 8648 ∈ ([176, 736, 1912, 3000, 3408, 3648, 3800, 4848, 5072, 6136, 7232, 7328, 7920, 8192, 8208, 8288, 8456, 8480, 8488] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c47
    rcases c47 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_47_176 (m / 8648)
      rw [show 8648 * (m / 8648) + 176 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_736 (m / 8648)
      rw [show 8648 * (m / 8648) + 736 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_1912 (m / 8648)
      rw [show 8648 * (m / 8648) + 1912 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_3000 (m / 8648)
      rw [show 8648 * (m / 8648) + 3000 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_3408 (m / 8648)
      rw [show 8648 * (m / 8648) + 3408 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_3648 (m / 8648)
      rw [show 8648 * (m / 8648) + 3648 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_3800 (m / 8648)
      rw [show 8648 * (m / 8648) + 3800 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_4848 (m / 8648)
      rw [show 8648 * (m / 8648) + 4848 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_5072 (m / 8648)
      rw [show 8648 * (m / 8648) + 5072 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_6136 (m / 8648)
      rw [show 8648 * (m / 8648) + 6136 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_7232 (m / 8648)
      rw [show 8648 * (m / 8648) + 7232 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_7328 (m / 8648)
      rw [show 8648 * (m / 8648) + 7328 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_7920 (m / 8648)
      rw [show 8648 * (m / 8648) + 7920 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8192 (m / 8648)
      rw [show 8648 * (m / 8648) + 8192 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8208 (m / 8648)
      rw [show 8648 * (m / 8648) + 8208 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8288 (m / 8648)
      rw [show 8648 * (m / 8648) + 8288 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8456 (m / 8648)
      rw [show 8648 * (m / 8648) + 8456 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8480 (m / 8648)
      rw [show 8648 * (m / 8648) + 8480 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_47_8488 (m / 8648)
      rw [show 8648 * (m / 8648) + 8488 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c53 : m % 5512 ∈ ([144, 640, 936, 960, 1024, 1056, 1136, 1912, 2272, 2472, 2760, 3000, 3856, 3928, 4312, 4400, 4704] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c53
    rcases c53 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_53_144 (m / 5512)
      rw [show 5512 * (m / 5512) + 144 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_640 (m / 5512)
      rw [show 5512 * (m / 5512) + 640 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_936 (m / 5512)
      rw [show 5512 * (m / 5512) + 936 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_960 (m / 5512)
      rw [show 5512 * (m / 5512) + 960 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_1024 (m / 5512)
      rw [show 5512 * (m / 5512) + 1024 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_1056 (m / 5512)
      rw [show 5512 * (m / 5512) + 1056 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_1136 (m / 5512)
      rw [show 5512 * (m / 5512) + 1136 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_1912 (m / 5512)
      rw [show 5512 * (m / 5512) + 1912 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_2272 (m / 5512)
      rw [show 5512 * (m / 5512) + 2272 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_2472 (m / 5512)
      rw [show 5512 * (m / 5512) + 2472 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_2760 (m / 5512)
      rw [show 5512 * (m / 5512) + 2760 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_3000 (m / 5512)
      rw [show 5512 * (m / 5512) + 3000 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_3856 (m / 5512)
      rw [show 5512 * (m / 5512) + 3856 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_3928 (m / 5512)
      rw [show 5512 * (m / 5512) + 3928 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_4312 (m / 5512)
      rw [show 5512 * (m / 5512) + 4312 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_4400 (m / 5512)
      rw [show 5512 * (m / 5512) + 4400 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_53_4704 (m / 5512)
      rw [show 5512 * (m / 5512) + 4704 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c59 : m % 13688 ∈ ([224, 368, 1160, 1328, 1432, 1616, 1880, 3056, 3832, 3968, 6536, 6552, 7984, 8456, 8600, 9136, 9296, 9792, 10488, 10536, 10968, 11104, 11384, 11456, 11904, 12056, 12672, 12856, 12952, 12968, 13232] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c59
    rcases c59 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_59_224 (m / 13688)
      rw [show 13688 * (m / 13688) + 224 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_368 (m / 13688)
      rw [show 13688 * (m / 13688) + 368 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_1160 (m / 13688)
      rw [show 13688 * (m / 13688) + 1160 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_1328 (m / 13688)
      rw [show 13688 * (m / 13688) + 1328 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_1432 (m / 13688)
      rw [show 13688 * (m / 13688) + 1432 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_1616 (m / 13688)
      rw [show 13688 * (m / 13688) + 1616 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_1880 (m / 13688)
      rw [show 13688 * (m / 13688) + 1880 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_3056 (m / 13688)
      rw [show 13688 * (m / 13688) + 3056 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_3832 (m / 13688)
      rw [show 13688 * (m / 13688) + 3832 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_3968 (m / 13688)
      rw [show 13688 * (m / 13688) + 3968 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_6536 (m / 13688)
      rw [show 13688 * (m / 13688) + 6536 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_6552 (m / 13688)
      rw [show 13688 * (m / 13688) + 6552 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_7984 (m / 13688)
      rw [show 13688 * (m / 13688) + 7984 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_8456 (m / 13688)
      rw [show 13688 * (m / 13688) + 8456 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_8600 (m / 13688)
      rw [show 13688 * (m / 13688) + 8600 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_9136 (m / 13688)
      rw [show 13688 * (m / 13688) + 9136 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_9296 (m / 13688)
      rw [show 13688 * (m / 13688) + 9296 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_9792 (m / 13688)
      rw [show 13688 * (m / 13688) + 9792 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_10488 (m / 13688)
      rw [show 13688 * (m / 13688) + 10488 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_10536 (m / 13688)
      rw [show 13688 * (m / 13688) + 10536 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_10968 (m / 13688)
      rw [show 13688 * (m / 13688) + 10968 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_11104 (m / 13688)
      rw [show 13688 * (m / 13688) + 11104 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_11384 (m / 13688)
      rw [show 13688 * (m / 13688) + 11384 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_11456 (m / 13688)
      rw [show 13688 * (m / 13688) + 11456 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_11904 (m / 13688)
      rw [show 13688 * (m / 13688) + 11904 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_12056 (m / 13688)
      rw [show 13688 * (m / 13688) + 12056 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_12672 (m / 13688)
      rw [show 13688 * (m / 13688) + 12672 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_12856 (m / 13688)
      rw [show 13688 * (m / 13688) + 12856 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_12952 (m / 13688)
      rw [show 13688 * (m / 13688) + 12952 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_12968 (m / 13688)
      rw [show 13688 * (m / 13688) + 12968 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_59_13232 (m / 13688)
      rw [show 13688 * (m / 13688) + 13232 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c61 : m % 7320 ∈ ([208, 1696, 1728, 2200, 2456, 3576, 3816, 5064, 5552, 5800, 6120, 7040] : List ℕ)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at c61
    rcases c61 with h|h|h|h|h|h|h|h|h|h|h|h
    · have hd := kill_61_208 (m / 7320)
      rw [show 7320 * (m / 7320) + 208 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_1696 (m / 7320)
      rw [show 7320 * (m / 7320) + 1696 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_1728 (m / 7320)
      rw [show 7320 * (m / 7320) + 1728 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_2200 (m / 7320)
      rw [show 7320 * (m / 7320) + 2200 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_2456 (m / 7320)
      rw [show 7320 * (m / 7320) + 2456 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_3576 (m / 7320)
      rw [show 7320 * (m / 7320) + 3576 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_3816 (m / 7320)
      rw [show 7320 * (m / 7320) + 3816 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_5064 (m / 7320)
      rw [show 7320 * (m / 7320) + 5064 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_5552 (m / 7320)
      rw [show 7320 * (m / 7320) + 5552 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_5800 (m / 7320)
      rw [show 7320 * (m / 7320) + 5800 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_6120 (m / 7320)
      rw [show 7320 * (m / 7320) + 6120 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
    · have hd := kill_61_7040 (m / 7320)
      rw [show 7320 * (m / 7320) + 7040 = m by omega] at hd
      exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases h16 : m % 16 = 0
  · exact h1 m hm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 c19 c23 c29 c31 c37 c41 c43 c47 c53 c59 c61 h16
  · exact h2 m hm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 c19 c23 c29 c31 c37 c41 c43 c47 c53 c59 c61 (by omega)

end OMA.R_mo_299705_R1_H1_R1_H1_R1
