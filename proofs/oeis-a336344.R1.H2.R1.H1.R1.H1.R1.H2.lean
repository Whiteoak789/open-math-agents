import OMAReductions.R_oeis_a336344_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a336344

def cfFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | fuel + 1, a, b + 1 => cfFuel fuel (b + 1) (a % (b + 1)) + 1

lemma cfLen_fuel (fuel a b : ℕ) (h : b ≤ fuel) : cfLen a b = cfFuel fuel a b := by
  induction b using Nat.strong_induction_on generalizing a fuel with
  | h b ih =>
    cases b with
    | zero =>
      cases fuel with
      | zero => simp [cfLen, cfFuel]
      | succ fuel => simp [cfLen, cfFuel]
    | succ b =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [cfLen, cfFuel]
        have hmod : a % (b + 1) < b + 1 := Nat.mod_lt _ (Nat.succ_pos _)
        have hle : a % (b + 1) ≤ fuel := by omega
        exact congrArg Nat.succ (ih (a % (b + 1)) hmod fuel (b + 1) hle)

lemma row (k r : ℕ) (hk : k ≤ 40) (_hr : r ≤ 800) (h0 : 0 < k)
    (hg : Nat.gcd k r = 1)
    (hc : cfFuel 2000 (k ^ 2) (r ^ 2 % k ^ 2) = 2 * cfFuel 2000 k (r % k) + 1) :
    Nat.gcd k r = 1 ∧
      cfLen (k ^ 2) (r ^ 2 % k ^ 2) = 2 * cfLen k (r % k) + 1 := by
  refine ⟨hg, ?_⟩
  have hden : r ^ 2 % k ^ 2 ≤ 2000 := by
    have hlt : r ^ 2 % k ^ 2 < k ^ 2 := Nat.mod_lt _ (Nat.pow_pos h0)
    have hsq : k ^ 2 ≤ 40 ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  have hres : r % k ≤ 2000 := by
    have hlt : r % k < k := Nat.mod_lt _ h0
    omega
  rw [cfLen_fuel 2000 (k ^ 2) (r ^ 2 % k ^ 2) hden, cfLen_fuel 2000 k (r % k) hres]
  exact hc

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff] at he
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 5 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 7 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 7 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 7 34 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 9 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 37 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 52 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 53 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 9 56 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 11 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 56 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 64 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 68 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 71 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 87 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 93 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 101 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 11 115 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 13 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 38 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 41 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 42 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 56 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 69 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 76 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 79 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 80 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 87 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 94 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 97 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 103 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 107 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 110 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 120 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 141 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 145 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 147 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 148 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 160 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 13 162 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 15 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 38 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 68 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 79 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 88 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 106 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 127 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 134 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 148 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 149 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 152 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 164 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 172 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 193 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 197 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 15 217 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 17 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 32 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 33 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 36 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 47 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 58 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 67 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 73 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 75 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 81 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 93 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 100 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 104 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 105 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 106 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 117 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 127 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 137 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 149 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 158 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 159 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 168 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 174 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 179 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 190 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 194 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 236 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 247 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 17 278 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 19 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 35 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 40 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 45 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 47 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 56 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 62 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 81 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 97 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 101 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 117 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 123 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 142 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 156 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 157 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 161 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 165 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 172 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 192 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 193 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 208 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 234 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 245 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 249 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 250 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 251 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 265 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 269 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 275 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 279 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 294 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 310 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 320 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 329 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 333 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 19 348 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 21 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 37 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 41 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 46 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 53 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 74 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 79 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 94 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 104 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 110 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 137 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 143 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 173 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 178 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 199 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 206 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 208 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 211 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 214 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 229 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 247 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 251 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 272 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 289 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 292 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 293 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 296 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 310 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 313 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 317 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 341 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 353 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 374 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 380 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 397 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 407 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 410 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 416 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 21 431 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 23 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 27 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 34 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 44 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 80 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 98 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 117 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 125 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 140 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 145 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 146 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 148 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 165 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 168 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 172 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 192 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 219 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 232 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 233 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 243 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 254 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 259 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 261 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 279 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 288 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 305 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 314 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 320 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 324 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 330 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 342 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 372 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 379 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 388 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 390 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 393 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 402 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 420 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 424 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 430 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 441 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 479 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 481 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 512 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 23 518 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 25 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 28 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 32 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 34 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 47 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 48 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 49 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 52 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 54 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 63 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 72 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 74 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 77 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 83 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 92 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 97 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 99 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 104 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 128 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 147 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 149 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 152 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 169 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 177 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 188 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 194 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 207 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 212 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 217 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 219 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 221 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 234 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 242 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 246 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 248 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 258 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 279 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 301 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 321 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 336 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 349 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 362 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 374 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 381 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 388 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 392 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 396 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 419 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 433 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 444 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 452 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 477 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 479 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 482 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 487 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 496 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 512 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 517 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 547 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 552 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 558 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 567 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 587 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 594 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 25 596 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  rcases he with rfl | he
  · dsimp
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff] at hr
    rcases hr with rfl | hr
    · exact row 27 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 34 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 41 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 56 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 61 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 64 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 67 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 85 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 94 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 97 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 119 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 122 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 142 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 148 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 160 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 164 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 184 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 194 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 202 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 227 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 229 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 250 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 268 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 272 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 275 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 305 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 313 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 319 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 335 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 352 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 358 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 380 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 386 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 404 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 418 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 446 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 484 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 485 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 488 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 490 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 509 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 524 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 539 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 553 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 560 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 574 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 589 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 592 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 596 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 598 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 659 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 680 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hr with rfl | hr
    · exact row 27 712 (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hr
  cases he
