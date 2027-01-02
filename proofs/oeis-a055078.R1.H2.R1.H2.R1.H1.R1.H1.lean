import OMAReductions.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a055078.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @Cube-Oakley

/-! Every number of the form 24n+4 is a sum of four squares of integers coprime to 6.
Write 6n+1 as a sum of four squares and apply a Hadamard transform to obtain four odd
squares. When three of them are divisible by 3, strip common factors of 3 and climb back
with a case of Realis' identity, following Z.-W. Sun, A result similar to Lagrange's
theorem, J. Number Theory 162 (2016), Lemma 2.2, https://arxiv.org/abs/1503.03743.
See also K. Kim and B.-K. Oh, A sum of squares not divisible by a prime, Prop. 2.4,
https://arxiv.org/abs/1805.03038. -/

namespace CubeOakleySixUnits

lemma sq3 (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  rw [sq, Int.mul_emod]
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> omega

lemma sq2 (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> omega

/-- One climb by a factor of nine, for a fixed choice of signs. -/
lemma climb (x y z : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h : (x + y + z) % 3 ≠ 0) :
    ∃ a b c : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ a % 3 ≠ 0 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2) :=
  ⟨x - 2 * y - 2 * z, y - 2 * x - 2 * z, z - 2 * x - 2 * y,
    by omega, by omega, by omega, by omega, by ring⟩

lemma climb' (x y z : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h : ¬ (x % 3 = 0 ∧ y % 3 = 0 ∧ z % 3 = 0)) :
    ∃ a b c : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ a % 3 ≠ 0 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  by_cases h1 : (x + y + z) % 3 ≠ 0
  · exact climb x y z hx hy hz h1
  by_cases h2 : (-x + y + z) % 3 ≠ 0
  · obtain ⟨a, b, c, h3, h4, h5, h6, h7⟩ := climb (-x) y z (by omega) hy hz h2
    exact ⟨a, b, c, h3, h4, h5, h6, by rw [h7]; ring⟩
  by_cases h2 : (x + -y + z) % 3 ≠ 0
  · obtain ⟨a, b, c, h3, h4, h5, h6, h7⟩ := climb x (-y) z hx (by omega) hz h2
    exact ⟨a, b, c, h3, h4, h5, h6, by rw [h7]; ring⟩
  · obtain ⟨a, b, c, h3, h4, h5, h6, h7⟩ := climb x y (-z) hx hy (by omega) (by omega)
    exact ⟨a, b, c, h3, h4, h5, h6, by rw [h7]; ring⟩

lemma sq_pos (x : ℤ) (hx : x % 2 = 1) : 1 ≤ x ^ 2 := by
  have : x ≠ 0 := by omega
  have := pow_pos (abs_pos.mpr this) 2
  rw [sq_abs] at this
  omega

lemma third (x : ℤ) (hx : x % 2 = 1) (h : x % 3 = 0) : ∃ a : ℤ, a % 2 = 1 ∧ x = 3 * a :=
  ⟨x / 3, by omega, by omega⟩

/-- Remove common factors of three from three odd squares. -/
lemma strip (m : ℕ) : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m →
    x % 2 = 1 → y % 2 = 1 → z % 2 = 1 →
    ∃ a b c : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧
      ¬ (a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0) ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x y z hm hx hy hz
  by_cases h : x % 3 = 0 ∧ y % 3 = 0 ∧ z % 3 = 0
  · obtain ⟨x', hx', rfl⟩ := third x hx h.1
    obtain ⟨y', hy', rfl⟩ := third y hy h.2.1
    obtain ⟨z', hz', rfl⟩ := third z hz h.2.2
    have p1 := sq_pos x' hx'
    have p2 := sq_pos y' hy'
    have p3 := sq_pos z' hz'
    have e : (3 * x') ^ 2 + (3 * y') ^ 2 + (3 * z') ^ 2 = 9 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by
      ring
    rw [e] at hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x' ^ 2 + y' ^ 2 + z' ^ 2 = k :=
      ⟨(x' ^ 2 + y' ^ 2 + z' ^ 2).toNat, by omega⟩
    obtain ⟨a, b, c, ha, hb, hc, hd, he⟩ := ih k (by omega) x' y' z' hk hx' hy' hz'
    obtain ⟨a', b', c', ha', hb', hc', hd', he'⟩ := climb' a b c ha hb hc hd
    exact ⟨a', b', c', ha', hb', hc', fun hh => hd' hh.1, by omega⟩
  · exact ⟨x, y, z, hx, hy, hz, h, hm⟩

def Good (s : ℤ) : Prop :=
  ∃ a b c d : ℤ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧
    a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 ∧ d % 3 ≠ 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = s

lemma fix (w x y z : ℤ) (hw : w % 2 = 1) (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h3 : w % 3 ≠ 0) (hs : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) % 3 = 1) :
    Good (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  have p1 := sq_pos x hx
  have p2 := sq_pos y hy
  have p3 := sq_pos z hz
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k :=
    ⟨(x ^ 2 + y ^ 2 + z ^ 2).toNat, by omega⟩
  obtain ⟨a, b, c, ha, hb, hc, hd, he⟩ := strip k x y z hk hx hy hz
  have rsq3w := sq3 w
  have rsq3a := sq3 a
  have rsq3b := sq3 b
  have rsq3c := sq3 c
  exact ⟨w, a, b, c, hw, ha, hb, hc, h3, by omega, by omega, by omega, by omega⟩

lemma fix_any (w x y z : ℤ) (hw : w % 2 = 1) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hz : z % 2 = 1) (hs : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) % 3 = 1) :
    Good (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  by_cases h1 : w % 3 ≠ 0
  · exact fix w x y z hw hx hy hz h1 hs
  by_cases h2 : x % 3 ≠ 0
  · have e : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = x ^ 2 + w ^ 2 + y ^ 2 + z ^ 2 := by ring
    rw [e] at hs ⊢
    exact fix x w y z hx hw hy hz h2 hs
  by_cases h3 : y % 3 ≠ 0
  · have e : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = y ^ 2 + w ^ 2 + x ^ 2 + z ^ 2 := by ring
    rw [e] at hs ⊢
    exact fix y w x z hy hw hx hz h3 hs
  · have e : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = z ^ 2 + w ^ 2 + x ^ 2 + y ^ 2 := by ring
    have rsq3w := sq3 w
    have rsq3x := sq3 x
    have rsq3y := sq3 y
    have rsq3z := sq3 z
    rw [e] at hs ⊢
    exact fix z w x y hz hw hx hy (by omega) hs

lemma conv (x : ℤ) (h2 : x % 2 = 1) (h3 : x % 3 ≠ 0) :
    x.natAbs ^ 2 % 6 = 1 ∧ ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  refine ⟨?_, by push_cast; rw [sq_abs]⟩
  have : x.natAbs % 6 = 1 ∨ x.natAbs % 6 = 5 := by omega
  rw [sq, Nat.mul_mod]
  rcases this with h | h <;> rw [h]

lemma main_int (n : ℤ) (a b c d : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 6 * n + 1) :
    Good (24 * n + 4) := by
  have rsq2a := sq2 a
  have rsq2b := sq2 b
  have rsq2c := sq2 c
  have rsq2d := sq2 d
  have e : (a + b + c + d) ^ 2 + (a + b - c - d) ^ 2 + (a - b + c - d) ^ 2 +
      (a - b - c + d) ^ 2 = 24 * n + 4 := by
    linear_combination 4 * h
  have g := fix_any (a + b + c + d) (a + b - c - d) (a - b + c - d) (a - b - c + d)
    (by omega) (by omega) (by omega) (by omega) (by rw [e]; omega)
  rwa [e] at g

end CubeOakleySixUnits

open CubeOakleySixUnits in
theorem OMA.solution : OMA.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (6 * n + 1)
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hx3, hy3, hz3, hw3, hs⟩ :=
    main_int n a b c d (by exact_mod_cast h)
  obtain ⟨u1, v1⟩ := conv x hx hx3
  obtain ⟨u2, v2⟩ := conv y hy hy3
  obtain ⟨u3, v3⟩ := conv z hz hz3
  obtain ⟨u4, v4⟩ := conv w hw hw3
  refine ⟨x.natAbs, y.natAbs, z.natAbs, w.natAbs, u1, u2, u3, u4, ?_⟩
  have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 + w.natAbs ^ 2 : ℕ) : ℤ) =
      ((24 * n + 4 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, v1, v2, v3, v4, hs]
    push_cast
    ring
  exact_mod_cast this
