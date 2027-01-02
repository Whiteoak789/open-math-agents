import OMAReductions.R_oeis_a060464_R1_H1_R1_H2_R1

/-!
# Multiples of three in (300,600] and a normalized test for 390

Credit: @mikkolaaks0. Source: https://oeis.org/A060464.
The statement is by @eitanteperman, the preceding splits by @jarrettbranch
and @walterreade. See also the independent table in A060464.R3.
The sum and difference substitution is classical.

There are exactly a hundred inputs. The first hypothesis, proved here by
explicit integer certificates, takes care of 99 of them. For the other
one we prove an equivalence with a constrained divisor and square test.
The cube residues modulo seven single out z. Modulo nine all variables
are 1 modulo three, so the difference of the other two is 3w. Modulo
thirteen at least one of the variables vanishes. We can order the two
other variables so that either z vanishes modulo thirteen, or d+3w
does, where d is their sum. No sign convention on d is required.

The certificates use numerical data from Joris Perrenet's archive
https://powersums.jorisperrenet.com/3rd-powers/3-3-n/
with attributions there to V. L. Gardiner, R. B. Lazarus and P. R. Stein,
K. Koyama, Y. Tsuruoka, H. Sekigawa, D. J. Bernstein, R. F. Lukes,
A.-S. Elsenhans and J. Jahnel, A. Bremner, J. Perrenet, A. R. Booker
and A. V. Sutherland. For 579 see https://arxiv.org/abs/2007.01209.
All identities are checked here. No representation of 390 is claimed.
-/

namespace OMA.R_oeis_a060464_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 600 → n % 3 = 0 → n ≠ 390 →
  ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∃ z d w : ℤ, 7 ∣ z ∧ z % 3 = 1 ∧ d % 3 = 2 ∧
    (13 ∣ z ∨ 13 ∣ d + 3*w) ∧ (d + 3*w) % 2 = 0 ∧
    d ∣ 390 - z^3 ∧ 4 * ((390 - z^3) / d) = d^2 + 27*w^2

theorem seven : ∀ a b c : ZMod 7,
    (390 : ZMod 7) = a^3+b^3+c^3 → a = 0 ∨ b = 0 ∨ c = 0 := by
  decide

set_option maxHeartbeats 900000 in
private theorem nine : ∀ a b c : ZMod 9,
    (390 : ZMod 9) = a^3+b^3+c^3 → a = 1 ∨ a = 4 ∨ a = 7 := by
  decide

set_option maxHeartbeats 1600000 in
private theorem thirteen : ∀ a b c : ZMod 13,
    (390 : ZMod 13) = a^3+b^3+c^3 → a = 0 ∨ b = 0 ∨ c = 0 := by
  decide

private theorem mod_three (a b c : ℤ) (h : 390 = a^3+b^3+c^3) : a % 3 = 1 := by
  have t := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at t
  have g (b : ℤ) (eq : (a : ZMod 9) = (b : ZMod 9)) : (9 : ℤ) ∣ a-b := by
    have ee : ((a-b : ℤ) : ZMod 9) = 0 := by push_cast; rw [eq,sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp ee
  rcases nine _ _ _ t with f|f|f
  · have := g 1 (by simpa using f)
    omega
  · have := g 4 (by simpa using f)
    omega
  · have := g 7 (by simpa using f)
    omega

private theorem ordered (x y z : ℤ) (h : 390 = x^3+y^3+z^3) (hz : 7 ∣ z)
    (ht : 13 ∣ z ∨ 13 ∣ x) : H2 := by
  have hx := mod_three x y z h
  have hy := mod_three y x z (by linear_combination h)
  have h3 := mod_three z x y (by linear_combination h)
  let d := x + y
  let w := (x-y)/3
  have hw : 3*w = x-y := by unfold w; omega
  have hd : d % 3 = 2 := by unfold d; omega
  have dn : d ≠ 0 := by omega
  have hx' : d + 3*w = 2*x := by unfold d; omega
  have he : 390 - z^3 = d*(x^2-x*y+y^2) := by
    unfold d
    linear_combination h
  refine ⟨z,d,w,hz,h3,hd,?_,by omega,⟨_,he⟩,?_⟩
  · rw [hx']
    omega
  · rw [he, Int.mul_ediv_cancel_left _ dn]
    unfold d
    linear_combination -3 * (3*w + (x-y)) * hw

theorem normalized_iff : H2 ↔ ∃ x y z : ℤ, 390 = x^3+y^3+z^3 := by
  constructor
  · rintro ⟨z,d,w,_,_,_,_,hp,hd,he⟩
    let x := (d+3*w)/2
    let y := (d-3*w)/2
    have e : x + y = d := by unfold x y; omega
    have f : x - y = 3*w := by unfold x y; omega
    have eq : 4 * (390 - z^3) = d * (d^2 + 27*w^2) := by
      rw [← he, mul_left_comm d, mul_comm d, Int.ediv_mul_cancel hd]
    have hsq : 27*w^2 = 3*(x-y)^2 := by rw [f]; ring
    rw [hsq,← e] at eq
    refine ⟨x,y,z,?_⟩
    have ee : 4*(390-(x^3+y^3+z^3)) = 0 := by linear_combination eq
    omega
  · rintro ⟨a,b,c,h⟩
    have move (x y z : ℤ) (e : 390 = x^3+y^3+z^3) (hz : 7 ∣ z) : H2 := by
      have t := congrArg (Int.cast : ℤ → ZMod 13) e
      push_cast at t
      have k := thirteen _ _ _ t
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at k
      norm_num at k
      rcases k with hx|hy|h0
      · exact ordered x y z e hz (.inr hx)
      · exact ordered y x z (by linear_combination e) hz (.inr hy)
      · exact ordered x y z e hz (.inl h0)
    have t := congrArg (Int.cast : ℤ → ZMod 7) h
    push_cast at t
    have k := seven _ _ _ t
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at k
    norm_num at k
    rcases k with ha|hb|hc
    · exact move b c a (by linear_combination h) ha
    · exact move a c b (by linear_combination h) hb
    · exact move a b c h hc


private theorem block0 (m : ℕ) (hl : 100 < m) (hu : m ≤ 110) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨-49, 44, 32, by decide⟩
  · exact ⟨7, -4, 3, by decide⟩
  · exact ⟨37, -32, -26, by decide⟩
  · exact ⟨-318760, 268952, 234734, by decide⟩
  · exact ⟨7, -3, -1, by decide⟩
  · exact ⟨-49068024704, 47835963799, 20549442727, by decide⟩
  · exact ⟨322082, -321142, -66319, by decide⟩
  · exact ⟨7, -3, 2, by decide⟩
  · exact ⟨7, -2, -2, by decide⟩
  · exact ⟨11, -10, -1, by decide⟩


private theorem block1 (m : ℕ) (hl : 110 < m) (hu : m ≤ 120) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨6, 5, -2, by decide⟩
  · exact ⟨7, -2, 1, by decide⟩
  · exact ⟨11, -10, 2, by decide⟩
  · exact ⟨6, 5, 1, by decide⟩
  · exact ⟨7, 1, 1, by decide⟩
  · exact ⟨-1057, 965, 656, by decide⟩
  · exact ⟨7, 2, 0, by decide⟩
  · exact ⟨13, -11, -8, by decide⟩
  · exact ⟨-5710, 5654, 1757, by decide⟩
  · exact ⟨8, -5, -3, by decide⟩


private theorem block2 (m : ℕ) (hl : 120 < m) (hu : m ≤ 130) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨10, -8, -5, by decide⟩
  · exact ⟨-266193616507, 241832223257, 167734571306, by decide⟩
  · exact ⟨7, 3, -1, by decide⟩
  · exact ⟨-47, 46, 19, by decide⟩
  · exact ⟨5, 5, 5, by decide⟩
  · exact ⟨7, 3, 2, by decide⟩
  · exact ⟨-59, 58, 22, by decide⟩
  · exact ⟨8, -4, -4, by decide⟩
  · exact ⟨8, -5, 0, by decide⟩
  · omega


private theorem block3 (m : ℕ) (hl : 130 < m) (hu : m ≤ 140) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨-97, 77, 77, by decide⟩
  · exact ⟨10, -9, 5, by decide⟩
  · exact ⟨7, 4, -2, by decide⟩
  · exact ⟨-49915, 41378, 37685, by decide⟩
  · exact ⟨6, 5, 4, by decide⟩
  · exact ⟨7, 4, 1, by decide⟩
  · exact ⟨-46, 38, 35, by decide⟩
  · exact ⟨8, -5, 3, by decide⟩
  · exact ⟨-506, 502, 145, by decide⟩
  · exact ⟨8859060149051, -8776520527687, -2680209928162, by decide⟩


private theorem block4 (m : ℕ) (hl : 140 < m) (hu : m ≤ 150) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨-26, 23, 18, by decide⟩
  · exact ⟨97, -95, -38, by decide⟩
  · exact ⟨-307, 284, 182, by decide⟩
  · exact ⟨6, 6, 0, by decide⟩
  · exact ⟨4460467, -4078175, -2755337, by decide⟩
  · exact ⟨131, -130, -37, by decide⟩
  · exact ⟨7, 5, -3, by decide⟩
  · exact ⟨-14882930, 14820289, 3460795, by decide⟩
  · exact ⟨8, -4, -1, by decide⟩
  · exact ⟨9, -7, 4, by decide⟩


private theorem block5 (m : ℕ) (hl : 150 < m) (hu : m ≤ 160) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨-14, 13, 10, by decide⟩
  · exact ⟨8, -4, 2, by decide⟩
  · exact ⟨6, 6, 3, by decide⟩
  · exact ⟨1933609, -1832411, -1024946, by decide⟩
  · exact ⟨-13, 11, 11, by decide⟩
  · exact ⟨7, 5, 0, by decide⟩
  · exact ⟨7, 4, 4, by decide⟩
  · exact ⟨17, -16, -7, by decide⟩
  · exact ⟨8, -3, -2, by decide⟩
  · exact ⟨10, -8, -2, by decide⟩


private theorem block6 (m : ℕ) (hl : 160 < m) (hu : m ≤ 170) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨14, -13, -4, by decide⟩
  · exact ⟨8, -3, 1, by decide⟩
  · exact ⟨10, -8, 1, by decide⟩
  · exact ⟨50, -49, -19, by decide⟩
  · exact ⟨7, 5, 3, by decide⟩
  · exact ⟨1237, -1112, -803, by decide⟩
  · exact ⟨29500376, -26109316, -19895059, by decide⟩
  · exact ⟨8, -2, 0, by decide⟩
  · exact ⟨-10148, 10147, 676, by decide⟩
  · exact ⟨8, -1, -1, by decide⟩


private theorem block7 (m : ℕ) (hl : 170 < m) (hu : m ≤ 180) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨8, 1, 0, by decide⟩
  · exact ⟨-142685, 130585, 87856, by decide⟩
  · exact ⟨8, 2, -1, by decide⟩
  · exact ⟨12, -11, 5, by decide⟩
  · exact ⟨-35, 34, 16, by decide⟩
  · exact ⟨8, 2, 2, by decide⟩
  · exact ⟨8, 3, -2, by decide⟩
  · exact ⟨-6460362461, 5441884459, 4769174146, by decide⟩
  · exact ⟨-28, 26, 17, by decide⟩
  · exact ⟨8, 3, 1, by decide⟩


private theorem block8 (m : ℕ) (hl : 180 < m) (hu : m ≤ 190) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨223, -212, -116, by decide⟩
  · exact ⟨14, -13, -1, by decide⟩
  · exact ⟨8, 4, -3, by decide⟩
  · exact ⟨10, -8, 4, by decide⟩
  · exact ⟨14, -13, 2, by decide⟩
  · exact ⟨7, 6, -1, by decide⟩
  · exact ⟨7, 7, -5, by decide⟩
  · exact ⟨53872419107, -53872166335, -1300749634, by decide⟩
  · exact ⟨7, 6, 2, by decide⟩
  · exact ⟨-551, 529, 268, by decide⟩


private theorem block9 (m : ℕ) (hl : 190 < m) (hu : m ≤ 200) (hne : 3*m ≠ 390) :
    ∃ x y z : ℤ, ((3*m : ℕ) : ℤ) = x^3+y^3+z^3 := by
  interval_cases m
  · exact ⟨8, 5, -4, by decide⟩
  · exact ⟨8, 4, 0, by decide⟩
  · exact ⟨143075750505019222645, -143070303858622169975, -6941531883806363291, by decide⟩
  · exact ⟨74, -73, -25, by decide⟩
  · exact ⟨40, -39, -16, by decide⟩
  · exact ⟨5657478787, -5097345554, -3650204951, by decide⟩
  · exact ⟨260, -244, -145, by decide⟩
  · exact ⟨11, -9, -2, by decide⟩
  · exact ⟨-4991, 4783, 2461, by decide⟩
  · exact ⟨-870406462, 870406166, 8762318, by decide⟩

theorem other_99 : H1 := by
  intro n hlo hhi hm hne
  let m := n / 3
  have heq : n = 3*m := by unfold m; omega
  rw [heq]
  by_cases b0 : m ≤ 110
  · exact block0 m (by omega) b0 (by omega)
  by_cases b1 : m ≤ 120
  · exact block1 m (by omega) b1 (by omega)
  by_cases b2 : m ≤ 130
  · exact block2 m (by omega) b2 (by omega)
  by_cases b3 : m ≤ 140
  · exact block3 m (by omega) b3 (by omega)
  by_cases b4 : m ≤ 150
  · exact block4 m (by omega) b4 (by omega)
  by_cases b5 : m ≤ 160
  · exact block5 m (by omega) b5 (by omega)
  by_cases b6 : m ≤ 170
  · exact block6 m (by omega) b6 (by omega)
  by_cases b7 : m ≤ 180
  · exact block7 m (by omega) b7 (by omega)
  by_cases b8 : m ≤ 190
  · exact block8 m (by omega) b8 (by omega)
  exact block9 m (by omega) (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1_H1_R1_H2_R1.H1 := by
  intro a b n hlo hhi hm
  by_cases eq : n = 390
  · subst n
    exact normalized_iff.mp b
  · exact a n hlo hhi hm eq

end OMA.R_oeis_a060464_R1_H1_R1_H2_R1_H1_R1
