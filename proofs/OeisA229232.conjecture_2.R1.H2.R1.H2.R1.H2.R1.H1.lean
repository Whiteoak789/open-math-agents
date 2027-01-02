import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA229232.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA229232.conjecture_2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @justinehler (incremental cycle construction and primality checker)
-- Cycles for every n ≤ 599 are built from [0, 1, 2] by inserting each new vertex into an edge.

namespace CubeCycle229232

private def noDiv6 (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt n (d * d) then true
    else if (n % d == 0) || (n % (d + 2) == 0) then false
    else noDiv6 n (d + 6) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if (n == 2) || (n == 3) then true
  else if (n % 2 == 0) || (n % 3 == 0) then false
  else Nat.blt n 724201 && noDiv6 n 5 141

private lemma noDiv6_sound (n : ℕ) :
    ∀ (fuel d : ℕ),
      d % 6 = 5 →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      n < (d + 6 * fuel) * (d + 6 * fuel) →
      noDiv6 n d fuel = true →
      ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, _, hlow, hbound, _ => by
    intro k hk2 hksq
    apply hlow k hk2
    by_contra hge
    push Not at hge
    have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
    simp at hbound
    omega
  | fuel + 1, d, hd6, hlow, hbound, hok => by
    unfold noDiv6 at hok
    by_cases hlt : n < d * d
    · intro k hk2 hksq
      apply hlow k hk2
      by_contra hge
      push Not at hge
      have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
      omega
    · have hblt : Nat.blt n (d * d) = false :=
        Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
      rw [hblt] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hmod_ne : ¬ ((n % d == 0) || (n % (d + 2) == 0)) = true := by
        intro hdiv
        rw [hdiv] at hok
        simp at hok
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hmod_ne
      have hd_ndvd : ¬ d ∣ n := fun hdvd => hmod_ne.1 (Nat.mod_eq_zero_of_dvd hdvd)
      have hd2_ndvd : ¬ (d + 2) ∣ n := fun hdvd => hmod_ne.2 (Nat.mod_eq_zero_of_dvd hdvd)
      have h2_ndvd : ¬ 2 ∣ n := hlow 2 (by omega) (by omega)
      have h3_ndvd : ¬ 3 ∣ n := hlow 3 (by omega) (by omega)
      have hok' : noDiv6 n (d + 6) fuel = true := by
        rw [if_neg (by simp [hmod_ne])] at hok
        exact hok
      apply noDiv6_sound n fuel (d + 6) (by omega) _ (by
        have heq : d + 6 + 6 * fuel = d + 6 * (fuel + 1) := by ring
        rwa [heq]) hok'
      intro k hk2 hkd
      by_cases hlt' : k < d
      · exact hlow k hk2 hlt'
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 1) / 2, by omega⟩ hdvd)
        · exact hd2_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 3) / 2, by omega⟩ hdvd)
        · intro hdvd; exact h3_ndvd (dvd_trans ⟨(d + 4) / 3, by omega⟩ hdvd)
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 5) / 2, by omega⟩ hdvd)

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases hlt2 : n < 2
  · simp [Nat.blt_eq, hlt2] at h
  · rw [if_neg (by simp [Nat.blt_eq, hlt2])] at h
    by_cases h23 : n = 2 ∨ n = 3
    · rcases h23 with rfl | rfl <;> decide
    · have h23b : ((n == 2) || (n == 3)) = false := by
        cases h2 : (n == 2) <;> cases h3 : (n == 3) <;> simp_all
      rw [h23b] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd23 : n % 2 = 0 ∨ n % 3 = 0
      · have hdb : ((n % 2 == 0) || (n % 3 == 0)) = true := by
          rcases hd23 with h2 | h3 <;> simp [*]
        rw [hdb] at h
        simp at h
      · push Not at hd23
        have hdb : ((n % 2 == 0) || (n % 3 == 0)) = false := by
          simp [hd23.1, hd23.2]
        rw [hdb] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        have hndvd := noDiv6_sound n 141 5 (by omega)
          (fun k hk2 hk5 => by
            have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
            rcases hk with rfl | rfl | rfl
            · intro hd; exact hd23.1 (Nat.mod_eq_zero_of_dvd hd)
            · intro hd; exact hd23.2 (Nat.mod_eq_zero_of_dvd hd)
            · intro hd; exact hd23.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by omega⟩ hd)))
          (by omega) h.2
        by_contra hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_sq : n.minFac * n.minFac ≤ n := by
          simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
        exact hndvd n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)

private def edgePrime (a b : ℕ) : Prop := (2 * (a + 1) * (b + 1) - 1).Prime

private lemma edgePrime_symm {a b : ℕ} (h : edgePrime a b) : edgePrime b a := by
  unfold edgePrime at h ⊢
  have heq : 2 * (b + 1) * (a + 1) - 1 = 2 * (a + 1) * (b + 1) - 1 := by ring_nf
  rwa [heq]

private def edgeOK (a b : ℕ) : Bool := isPrimeFast (2 * (a + 1) * (b + 1) - 1)

private lemma edgePrime_of_edgeOK {a b : ℕ} (h : edgeOK a b = true) : edgePrime a b :=
  prime_of_isPrimeFast h

private def GoodCycle (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n ∧
  L.Nodup ∧
  (∀ x ∈ L, x < n) ∧
  ∀ i (hi : i < L.length),
    edgePrime (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))

private def hasEdge (L : List ℕ) (a b : ℕ) : Prop :=
  ∃ i : ℕ, ∃ hi : i < L.length,
    let x := L[i]'hi
    let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private lemma GoodCycle_rotate {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (r : ℕ) :
    GoodCycle n (L.rotate r) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  refine ⟨by simp [hlen], List.nodup_rotate.mpr hnd, ?_, ?_⟩
  · intro x hx
    exact hlt x (List.mem_rotate.mp hx)
  · intro i hi
    have hiL : i < L.length := by simpa using hi
    have hpos : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hiL
    have hj : (i + r) % L.length < L.length := Nat.mod_lt _ hpos
    have he := hedge ((i + r) % L.length) hj
    have heq1 : (L.rotate r)[i]'hi = L[(i + r) % L.length]'hj := by
      simp [List.getElem_rotate]
    have hmod_idx : ((i + 1) % L.length + r) % L.length = ((i + r) % L.length + 1) % L.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    have heq2 : (L.rotate r)[(i + 1) % (L.rotate r).length]'(Nat.mod_lt _ (by simpa using hpos)) =
        L[((i + r) % L.length + 1) % L.length]'(Nat.mod_lt _ hpos) := by
      have hlenr : (L.rotate r).length = L.length := List.length_rotate L r
      simp only [List.getElem_rotate, hlenr]
      congr 1
    rw [heq1, heq2]
    exact he

private lemma GoodCycle_cons {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n)
    (h1 : edgePrime n (L.headD 0)) (h2 : edgePrime (L.getLastD 0) n) :
    GoodCycle (n + 1) (n :: L) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  have hLpos : 0 < L.length := by omega
  have hne : L ≠ [] := List.ne_nil_of_length_pos hLpos
  have hhead : L.headD 0 = L[0]'hLpos := by
    cases L with
    | nil => contradiction
    | cons a t => rfl
  have hlast : L.getLastD 0 = L[L.length - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hnotmem : n ∉ L := fun hm => Nat.lt_irrefl n (hlt n hm)
  refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact Nat.lt_trans (hlt x hmem) (Nat.lt_succ_self n)
  · intro i hi
    have hi_le : i ≤ L.length := by simpa using Nat.lt_succ_iff.mp hi
    by_cases h0 : i = 0
    · subst h0
      simp only [List.getElem_cons_zero]
      have hmod1 : (0 + 1) % (n :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
      have hval : (n :: L)[(0 + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[0]'hLpos := by
        simp only [hmod1, List.getElem_cons_succ]
      rw [hval, ← hhead]
      exact h1
    · by_cases hlast_i : i = L.length
      · subst hlast_i
        have hmod0 : (L.length + 1) % (n :: L).length = 0 := by simp
        have hval1 : (n :: L)[L.length]'hi = L[L.length - 1]'(by omega) := by
          cases L with
          | nil => simp at hLpos
          | cons hd tl =>
            simp only [List.length_cons, Nat.add_sub_cancel]
            exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
        have hval2 : (n :: L)[(L.length + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = n := by
          simp only [hmod0, List.getElem_cons_zero]
        rw [hval1, hval2, ← hlast]
        exact h2
      · have hlt_i : i < L.length := Nat.lt_of_le_of_ne hi_le hlast_i
        have hsub : i - 1 < L.length := by omega
        have hmod_s : (i + 1) % (n :: L).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        have hval1 : (n :: L)[i]'hi = L[i - 1]'hsub := by
          cases i with
          | zero => contradiction
          | succ k =>
            exact List.getElem_cons_succ n L k (by omega)
        have hval2 : (n :: L)[(i + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[i]'hlt_i := by
          simp only [hmod_s, List.getElem_cons_succ]
        have hmod_sub : (i - 1 + 1) % L.length = i := by
          have : i - 1 + 1 = i := by omega
          rw [this, Nat.mod_eq_of_lt hlt_i]
        rw [hval1, hval2]
        have he := hedge (i - 1) hsub
        simpa [hmod_sub] using he

private def splitB0 : ℕ → ℕ × ℕ
  | 3 => (0, 2)
  | 4 => (1, 2)
  | 5 => (0, 3)
  | 6 => (0, 5)
  | 7 => (2, 4)
  | 8 => (3, 5)
  | 9 => (2, 3)
  | 10 => (5, 8)
  | 11 => (2, 9)
  | 12 => (3, 8)
  | 13 => (8, 10)
  | 14 => (4, 7)
  | 15 => (0, 6)
  | _ => (0, 0)

private def splitB1 : ℕ → ℕ × ℕ
  | 0 => (7, 14)
  | 1 => (9, 11)
  | 2 => (0, 15)
  | 3 => (1, 4)
  | 4 => (0, 1)
  | 5 => (5, 6)
  | 6 => (4, 19)
  | 7 => (4, 14)
  | 8 => (3, 9)
  | 9 => (1, 19)
  | 10 => (11, 17)
  | 11 => (3, 12)
  | 12 => (2, 7)
  | 13 => (10, 13)
  | 14 => (9, 24)
  | 15 => (19, 22)
  | _ => (0, 0)

private def splitB2 : ℕ → ℕ × ℕ
  | 0 => (9, 17)
  | 1 => (3, 24)
  | 2 => (11, 26)
  | 3 => (15, 18)
  | 4 => (9, 30)
  | 5 => (8, 13)
  | 6 => (5, 10)
  | 7 => (5, 21)
  | 8 => (1, 25)
  | 9 => (5, 39)
  | 10 => (9, 36)
  | 11 => (13, 37)
  | 12 => (2, 28)
  | 13 => (6, 15)
  | 14 => (2, 44)
  | 15 => (11, 34)
  | _ => (0, 0)

private def splitB3 : ℕ → ℕ × ℕ
  | 0 => (15, 45)
  | 1 => (1, 40)
  | 2 => (21, 39)
  | 3 => (6, 45)
  | 4 => (13, 43)
  | 5 => (5, 38)
  | 6 => (5, 53)
  | 7 => (10, 29)
  | 8 => (5, 54)
  | 9 => (38, 53)
  | 10 => (10, 55)
  | 11 => (10, 58)
  | 12 => (6, 51)
  | 13 => (26, 34)
  | 14 => (1, 49)
  | 15 => (9, 42)
  | _ => (0, 0)

private def splitB4 : ℕ → ℕ × ℕ
  | 0 => (34, 61)
  | 1 => (9, 63)
  | 2 => (45, 51)
  | 3 => (26, 61)
  | 4 => (15, 48)
  | 5 => (9, 65)
  | 6 => (29, 55)
  | 7 => (9, 69)
  | 8 => (42, 63)
  | 9 => (34, 64)
  | 10 => (9, 71)
  | 11 => (5, 56)
  | 12 => (10, 59)
  | 13 => (9, 74)
  | 14 => (5, 75)
  | 15 => (64, 73)
  | _ => (0, 0)

private def splitB5 : ℕ → ℕ × ℕ
  | 0 => (15, 68)
  | 1 => (51, 66)
  | 2 => (1, 62)
  | 3 => (29, 70)
  | 4 => (9, 77)
  | 5 => (70, 83)
  | 6 => (10, 76)
  | 7 => (29, 83)
  | 8 => (34, 73)
  | 9 => (1, 82)
  | 10 => (51, 81)
  | 11 => (26, 67)
  | 12 => (73, 88)
  | 13 => (38, 57)
  | 14 => (1, 89)
  | 15 => (10, 86)
  | _ => (0, 0)

private def splitB6 : ℕ → ℕ × ℕ
  | 0 => (74, 77)
  | 1 => (62, 82)
  | 2 => (9, 84)
  | 3 => (51, 90)
  | 4 => (10, 95)
  | 5 => (51, 99)
  | 6 => (51, 101)
  | 7 => (89, 94)
  | 8 => (1, 94)
  | 9 => (75, 78)
  | 10 => (67, 91)
  | 11 => (1, 104)
  | 12 => (83, 87)
  | 13 => (62, 97)
  | 14 => (75, 105)
  | 15 => (15, 80)
  | _ => (0, 0)

private def splitB7 : ℕ → ℕ × ℕ
  | 0 => (97, 109)
  | 1 => (75, 110)
  | 2 => (51, 102)
  | 3 => (10, 100)
  | 4 => (100, 115)
  | 5 => (99, 101)
  | 6 => (104, 107)
  | 7 => (1, 107)
  | 8 => (74, 96)
  | 9 => (91, 106)
  | 10 => (51, 114)
  | 11 => (107, 119)
  | 12 => (110, 113)
  | 13 => (74, 120)
  | 14 => (102, 114)
  | 15 => (97, 112)
  | _ => (0, 0)

private def splitB8 : ℕ → ℕ × ℕ
  | 0 => (10, 115)
  | 1 => (38, 93)
  | 2 => (91, 121)
  | 3 => (80, 111)
  | 4 => (51, 122)
  | 5 => (97, 127)
  | 6 => (38, 129)
  | 7 => (9, 98)
  | 8 => (100, 116)
  | 9 => (93, 129)
  | 10 => (74, 125)
  | 11 => (26, 91)
  | 12 => (9, 135)
  | 13 => (102, 126)
  | 14 => (1, 119)
  | 15 => (74, 138)
  | _ => (0, 0)

private def splitB9 : ℕ → ℕ × ℕ
  | 0 => (15, 111)
  | 1 => (26, 139)
  | 2 => (9, 140)
  | 3 => (51, 132)
  | 4 => (62, 109)
  | 5 => (1, 142)
  | 6 => (15, 144)
  | 7 => (1, 149)
  | 8 => (91, 139)
  | 9 => (38, 134)
  | 10 => (1, 151)
  | 11 => (9, 146)
  | 12 => (102, 141)
  | 13 => (67, 106)
  | 14 => (15, 150)
  | 15 => (38, 153)
  | _ => (0, 0)

private def splitB10 : ℕ → ℕ × ℕ
  | 0 => (109, 148)
  | 1 => (26, 145)
  | 2 => (93, 137)
  | 3 => (62, 148)
  | 4 => (9, 155)
  | 5 => (9, 164)
  | 6 => (109, 160)
  | 7 => (38, 159)
  | 8 => (132, 147)
  | 9 => (38, 167)
  | 10 => (15, 158)
  | 11 => (86, 95)
  | 12 => (1, 154)
  | 13 => (67, 157)
  | 14 => (9, 165)
  | 15 => (151, 154)
  | _ => (0, 0)

private def splitB11 : ℕ → ℕ × ℕ
  | 0 => (9, 174)
  | 1 => (86, 171)
  | 2 => (74, 143)
  | 3 => (51, 147)
  | 4 => (111, 144)
  | 5 => (1, 172)
  | 6 => (9, 176)
  | 7 => (158, 170)
  | 8 => (1, 181)
  | 9 => (1, 184)
  | 10 => (86, 177)
  | 11 => (91, 152)
  | 12 => (62, 163)
  | 13 => (51, 179)
  | 14 => (10, 128)
  | 15 => (179, 189)
  | _ => (0, 0)

private def splitB12 : ℕ → ℕ × ℕ
  | 0 => (62, 188)
  | 1 => (155, 164)
  | 2 => (10, 190)
  | 3 => (141, 156)
  | 4 => (190, 194)
  | 5 => (26, 161)
  | 6 => (29, 87)
  | 7 => (115, 128)
  | 8 => (51, 189)
  | 9 => (147, 179)
  | 10 => (74, 178)
  | 11 => (67, 173)
  | 12 => (9, 182)
  | 13 => (1, 185)
  | 14 => (9, 204)
  | 15 => (9, 206)
  | _ => (0, 0)

private def splitB13 : ℕ → ℕ × ℕ
  | 0 => (10, 194)
  | 1 => (109, 166)
  | 2 => (170, 183)
  | 3 => (154, 175)
  | 4 => (9, 207)
  | 5 => (93, 162)
  | 6 => (128, 199)
  | 7 => (115, 199)
  | 8 => (26, 197)
  | 9 => (91, 187)
  | 10 => (10, 208)
  | 11 => (15, 170)
  | 12 => (10, 218)
  | 13 => (1, 205)
  | 14 => (62, 192)
  | 15 => (109, 209)
  | _ => (0, 0)

private def splitB14 : ℕ → ℕ × ℕ
  | 0 => (26, 216)
  | 1 => (86, 186)
  | 2 => (1, 221)
  | 3 => (1, 226)
  | 4 => (93, 213)
  | 5 => (1, 227)
  | 6 => (10, 220)
  | 7 => (26, 224)
  | 8 => (67, 203)
  | 9 => (10, 230)
  | 10 => (170, 219)
  | 11 => (166, 209)
  | 12 => (111, 180)
  | 13 => (87, 198)
  | 14 => (67, 232)
  | 15 => (93, 228)
  | _ => (0, 0)

private def splitB15 : ℕ → ℕ × ℕ
  | 0 => (93, 239)
  | 1 => (74, 202)
  | 2 => (1, 229)
  | 3 => (228, 239)
  | 4 => (220, 230)
  | 5 => (186, 225)
  | 6 => (62, 222)
  | 7 => (91, 217)
  | 8 => (10, 233)
  | 9 => (147, 201)
  | 10 => (166, 235)
  | 11 => (9, 212)
  | 12 => (111, 236)
  | 13 => (178, 202)
  | 14 => (9, 251)
  | 15 => (180, 236)
  | _ => (0, 0)

private def splitB16 : ℕ → ℕ × ℕ
  | 0 => (212, 251)
  | 1 => (1, 242)
  | 2 => (183, 210)
  | 3 => (128, 214)
  | 4 => (186, 245)
  | 5 => (86, 225)
  | 6 => (233, 248)
  | 7 => (9, 254)
  | 8 => (111, 252)
  | 9 => (38, 169)
  | 10 => (86, 261)
  | 11 => (201, 249)
  | 12 => (38, 265)
  | 13 => (9, 263)
  | 14 => (26, 231)
  | 15 => (1, 257)
  | _ => (0, 0)

private def splitB17 : ℕ → ℕ × ℕ
  | 0 => (214, 259)
  | 1 => (254, 263)
  | 2 => (91, 247)
  | 3 => (15, 219)
  | 4 => (179, 191)
  | 5 => (38, 268)
  | 6 => (109, 223)
  | 7 => (62, 246)
  | 8 => (109, 278)
  | 9 => (26, 270)
  | 10 => (9, 269)
  | 11 => (202, 253)
  | 12 => (111, 264)
  | 13 => (26, 281)
  | 14 => (166, 250)
  | 15 => (1, 271)
  | _ => (0, 0)

private def splitB18 : ℕ → ℕ × ℕ
  | 0 => (9, 282)
  | 1 => (91, 274)
  | 2 => (180, 255)
  | 3 => (26, 285)
  | 4 => (38, 277)
  | 5 => (223, 278)
  | 6 => (15, 275)
  | 7 => (109, 280)
  | 8 => (91, 289)
  | 9 => (111, 284)
  | 10 => (280, 295)
  | 11 => (10, 248)
  | 12 => (15, 294)
  | 13 => (169, 265)
  | 14 => (26, 291)
  | 15 => (62, 279)
  | _ => (0, 0)

private def splitB19 : ℕ → ℕ × ℕ
  | 0 => (10, 299)
  | 1 => (15, 300)
  | 2 => (291, 302)
  | 3 => (26, 302)
  | 4 => (62, 303)
  | 5 => (291, 306)
  | 6 => (91, 296)
  | 7 => (109, 295)
  | 8 => (278, 293)
  | 9 => (67, 238)
  | 10 => (1, 287)
  | 11 => (86, 266)
  | 12 => (26, 307)
  | 13 => (74, 241)
  | 14 => (93, 240)
  | 15 => (1, 314)
  | _ => (0, 0)

private def splitB20 : ℕ → ℕ × ℕ
  | 0 => (169, 301)
  | 1 => (15, 305)
  | 2 => (74, 317)
  | 3 => (62, 308)
  | 4 => (15, 321)
  | 5 => (166, 286)
  | 6 => (91, 310)
  | 7 => (87, 237)
  | 8 => (10, 304)
  | 9 => (1, 319)
  | 10 => (240, 318)
  | 11 => (1, 329)
  | 12 => (93, 318)
  | 13 => (62, 323)
  | 14 => (109, 311)
  | 15 => (26, 316)
  | _ => (0, 0)

private def splitB21 : ℕ → ℕ × ℕ
  | 0 => (219, 275)
  | 1 => (304, 328)
  | 2 => (10, 328)
  | 3 => (111, 297)
  | 4 => (128, 259)
  | 5 => (91, 326)
  | 6 => (111, 339)
  | 7 => (109, 334)
  | 8 => (128, 340)
  | 9 => (29, 198)
  | 10 => (169, 320)
  | 11 => (111, 342)
  | 12 => (180, 290)
  | 13 => (26, 335)
  | 14 => (9, 288)
  | 15 => (231, 270)
  | _ => (0, 0)

private def splitB22 : ℕ → ℕ × ℕ
  | 0 => (109, 343)
  | 1 => (38, 292)
  | 2 => (93, 332)
  | 3 => (335, 349)
  | 4 => (15, 324)
  | 5 => (219, 336)
  | 6 => (259, 340)
  | 7 => (86, 315)
  | 8 => (198, 345)
  | 9 => (316, 335)
  | 10 => (62, 333)
  | 11 => (62, 362)
  | 12 => (26, 349)
  | 13 => (91, 341)
  | 14 => (266, 315)
  | 15 => (38, 353)
  | _ => (0, 0)

private def splitB23 : ℕ → ℕ × ℕ
  | 0 => (292, 353)
  | 1 => (15, 356)
  | 2 => (1, 331)
  | 3 => (219, 357)
  | 4 => (93, 354)
  | 5 => (74, 322)
  | 6 => (74, 373)
  | 7 => (86, 359)
  | 8 => (341, 365)
  | 9 => (26, 364)
  | 10 => (315, 359)
  | 11 => (67, 313)
  | 12 => (74, 374)
  | 13 => (342, 347)
  | 14 => (38, 367)
  | 15 => (62, 363)
  | _ => (0, 0)

private def splitB24 : ℕ → ℕ × ℕ
  | 0 => (9, 350)
  | 1 => (1, 370)
  | 2 => (74, 380)
  | 3 => (9, 384)
  | 4 => (274, 289)
  | 5 => (1, 385)
  | 6 => (290, 348)
  | 7 => (1, 389)
  | 8 => (93, 372)
  | 9 => (9, 387)
  | 10 => (91, 365)
  | 11 => (1, 391)
  | 12 => (29, 345)
  | 13 => (62, 383)
  | 14 => (38, 382)
  | 15 => (26, 377)
  | _ => (0, 0)

private def splitB25 : ℕ → ℕ × ℕ
  | 0 => (385, 389)
  | 1 => (331, 370)
  | 2 => (9, 393)
  | 3 => (322, 373)
  | 4 => (1, 395)
  | 5 => (38, 398)
  | 6 => (341, 376)
  | 7 => (87, 327)
  | 8 => (315, 378)
  | 9 => (274, 388)
  | 10 => (365, 394)
  | 11 => (15, 369)
  | 12 => (67, 379)
  | 13 => (109, 352)
  | 14 => (26, 399)
  | 15 => (91, 394)
  | _ => (0, 0)

private def splitB26 : ℕ → ℕ × ℕ
  | 0 => (74, 386)
  | 1 => (26, 414)
  | 2 => (274, 409)
  | 3 => (62, 397)
  | 4 => (266, 366)
  | 5 => (62, 419)
  | 6 => (67, 412)
  | 7 => (180, 348)
  | 8 => (1, 404)
  | 9 => (376, 406)
  | 10 => (9, 402)
  | 11 => (322, 403)
  | 12 => (109, 413)
  | 13 => (9, 426)
  | 14 => (169, 346)
  | 15 => (87, 407)
  | _ => (0, 0)

private def splitB27 : ℕ → ℕ × ℕ
  | 0 => (87, 431)
  | 1 => (67, 422)
  | 2 => (91, 415)
  | 3 => (191, 276)
  | 4 => (91, 434)
  | 5 => (74, 416)
  | 6 => (198, 360)
  | 7 => (1, 424)
  | 8 => (169, 430)
  | 9 => (219, 371)
  | 10 => (74, 437)
  | 11 => (67, 433)
  | 12 => (29, 396)
  | 13 => (334, 343)
  | 14 => (74, 442)
  | 15 => (348, 423)
  | _ => (0, 0)

private def splitB28 : ℕ → ℕ × ℕ
  | 0 => (365, 410)
  | 1 => (74, 446)
  | 2 => (191, 435)
  | 3 => (62, 421)
  | 4 => (9, 429)
  | 5 => (348, 390)
  | 6 => (169, 440)
  | 7 => (1, 439)
  | 8 => (395, 404)
  | 9 => (434, 436)
  | 10 => (87, 432)
  | 11 => (290, 390)
  | 12 => (74, 449)
  | 13 => (290, 459)
  | 14 => (198, 438)
  | 15 => (67, 443)
  | _ => (0, 0)

private def splitB29 : ℕ → ℕ × ℕ
  | 0 => (109, 428)
  | 1 => (86, 375)
  | 2 => (1, 455)
  | 3 => (1, 466)
  | 4 => (429, 452)
  | 5 => (1, 467)
  | 6 => (109, 464)
  | 7 => (111, 347)
  | 8 => (128, 344)
  | 9 => (87, 458)
  | 10 => (29, 444)
  | 11 => (91, 436)
  | 12 => (1, 469)
  | 13 => (87, 473)
  | 14 => (128, 472)
  | 15 => (26, 417)
  | _ => (0, 0)

private def splitB30 : ℕ → ℕ × ℕ
  | 0 => (29, 474)
  | 1 => (334, 445)
  | 2 => (198, 462)
  | 3 => (198, 482)
  | 4 => (410, 448)
  | 5 => (128, 478)
  | 6 => (15, 411)
  | 7 => (1, 476)
  | 8 => (29, 480)
  | 9 => (15, 486)
  | 10 => (455, 466)
  | 11 => (86, 465)
  | 12 => (9, 452)
  | 13 => (10, 338)
  | 14 => (87, 477)
  | 15 => (276, 435)
  | _ => (0, 0)

private def splitB31 : ℕ → ℕ × ℕ
  | 0 => (344, 472)
  | 1 => (322, 427)
  | 2 => (93, 392)
  | 3 => (322, 497)
  | 4 => (29, 488)
  | 5 => (29, 500)
  | 6 => (1, 487)
  | 7 => (15, 489)
  | 8 => (9, 492)
  | 9 => (10, 493)
  | 10 => (91, 475)
  | 11 => (452, 492)
  | 12 => (169, 454)
  | 13 => (1, 502)
  | 14 => (276, 495)
  | 15 => (466, 467)
  | _ => (0, 0)

private def splitB32 : ℕ → ℕ × ℕ
  | 0 => (9, 504)
  | 1 => (128, 485)
  | 2 => (10, 505)
  | 3 => (93, 498)
  | 4 => (29, 501)
  | 5 => (62, 451)
  | 6 => (93, 515)
  | 7 => (38, 405)
  | 8 => (338, 493)
  | 9 => (1, 509)
  | 10 => (29, 516)
  | 11 => (109, 470)
  | 12 => (1, 521)
  | 13 => (498, 515)
  | 14 => (376, 425)
  | 15 => (9, 512)
  | _ => (0, 0)

private def splitB33 : ℕ → ℕ × ℕ
  | 0 => (128, 513)
  | 1 => (26, 479)
  | 2 => (109, 523)
  | 3 => (86, 491)
  | 4 => (1, 524)
  | 5 => (87, 494)
  | 6 => (38, 519)
  | 7 => (169, 508)
  | 8 => (91, 506)
  | 9 => (392, 498)
  | 10 => (169, 535)
  | 11 => (109, 530)
  | 12 => (219, 441)
  | 13 => (476, 487)
  | 14 => (111, 471)
  | 15 => (128, 528)
  | _ => (0, 0)

private def splitB34 : ℕ → ℕ × ℕ
  | 0 => (1, 532)
  | 1 => (128, 543)
  | 2 => (516, 522)
  | 3 => (322, 499)
  | 4 => (38, 534)
  | 5 => (38, 548)
  | 6 => (169, 538)
  | 7 => (109, 539)
  | 8 => (38, 549)
  | 9 => (454, 508)
  | 10 => (109, 551)
  | 11 => (15, 503)
  | 12 => (551, 554)
  | 13 => (87, 533)
  | 14 => (528, 543)
  | 15 => (338, 520)
  | _ => (0, 0)

private def splitB35 : ℕ → ℕ × ℕ
  | 0 => (109, 554)
  | 1 => (87, 557)
  | 2 => (91, 536)
  | 3 => (128, 545)
  | 4 => (198, 483)
  | 5 => (479, 529)
  | 6 => (1, 544)
  | 7 => (93, 518)
  | 8 => (479, 565)
  | 9 => (91, 562)
  | 10 => (348, 453)
  | 11 => (10, 514)
  | 12 => (87, 561)
  | 13 => (29, 522)
  | 14 => (109, 560)
  | 15 => (10, 571)
  | _ => (0, 0)

private def splitB36 : ℕ → ℕ × ℕ
  | 0 => (219, 540)
  | 1 => (514, 571)
  | 2 => (29, 573)
  | 3 => (87, 572)
  | 4 => (10, 575)
  | 5 => (86, 531)
  | 6 => (87, 579)
  | 7 => (62, 517)
  | 8 => (15, 555)
  | 9 => (495, 510)
  | 10 => (445, 481)
  | 11 => (38, 552)
  | 12 => (9, 527)
  | 13 => (532, 544)
  | 14 => (510, 585)
  | 15 => (276, 510)
  | _ => (0, 0)

private def splitB37 : ℕ → ℕ × ℕ
  | 0 => (128, 563)
  | 1 => (67, 463)
  | 2 => (111, 542)
  | 3 => (1, 566)
  | 4 => (445, 586)
  | 5 => (522, 573)
  | 6 => (169, 550)
  | _ => (0, 0)

private def splitEdge (n : ℕ) : ℕ × ℕ :=
  match n / 16 with
  | 0 => splitB0 (n % 16)
  | 1 => splitB1 (n % 16)
  | 2 => splitB2 (n % 16)
  | 3 => splitB3 (n % 16)
  | 4 => splitB4 (n % 16)
  | 5 => splitB5 (n % 16)
  | 6 => splitB6 (n % 16)
  | 7 => splitB7 (n % 16)
  | 8 => splitB8 (n % 16)
  | 9 => splitB9 (n % 16)
  | 10 => splitB10 (n % 16)
  | 11 => splitB11 (n % 16)
  | 12 => splitB12 (n % 16)
  | 13 => splitB13 (n % 16)
  | 14 => splitB14 (n % 16)
  | 15 => splitB15 (n % 16)
  | 16 => splitB16 (n % 16)
  | 17 => splitB17 (n % 16)
  | 18 => splitB18 (n % 16)
  | 19 => splitB19 (n % 16)
  | 20 => splitB20 (n % 16)
  | 21 => splitB21 (n % 16)
  | 22 => splitB22 (n % 16)
  | 23 => splitB23 (n % 16)
  | 24 => splitB24 (n % 16)
  | 25 => splitB25 (n % 16)
  | 26 => splitB26 (n % 16)
  | 27 => splitB27 (n % 16)
  | 28 => splitB28 (n % 16)
  | 29 => splitB29 (n % 16)
  | 30 => splitB30 (n % 16)
  | 31 => splitB31 (n % 16)
  | 32 => splitB32 (n % 16)
  | 33 => splitB33 (n % 16)
  | 34 => splitB34 (n % 16)
  | 35 => splitB35 (n % 16)
  | 36 => splitB36 (n % 16)
  | 37 => splitB37 (n % 16)
  | _ => (0, 0)

private def noRepeatFrom (a b : ℕ) (j : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let p := splitEdge j
    if (p.1 == a) && (p.2 == b) then false
    else noRepeatFrom a b (j + 1) count

private lemma noRepeatFrom_sound (a b : ℕ) :
    ∀ (count j : ℕ), noRepeatFrom a b j count = true →
      ∀ k, j ≤ k → k < j + count → splitEdge k ≠ (a, b)
  | 0, j, _ => by intro k h1 h2; omega
  | count + 1, j, h => by
    unfold noRepeatFrom at h
    dsimp only at h
    by_cases heq : splitEdge j = (a, b)
    · simp [heq] at h
    · have hb : (((splitEdge j).1 == a) && ((splitEdge j).2 == b)) = false := by
        cases h1 : (splitEdge j).1 == a <;> cases h2 : (splitEdge j).2 == b <;> simp_all [Prod.ext_iff]
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro k hk1 hk2
      by_cases hkj : k = j
      · subst hkj; exact heq
      · exact noRepeatFrom_sound a b count (j + 1) h k (by omega) (by omega)

private def noRepeatChunked (a b lo hi : ℕ) : Bool :=
  let total := hi - lo
  let step := 80
  let c0 := min step total
  let c1 := min step (total - c0)
  let c2 := min step (total - c0 - c1)
  let c3 := min step (total - c0 - c1 - c2)
  let c4 := min step (total - c0 - c1 - c2 - c3)
  let c5 := min step (total - c0 - c1 - c2 - c3 - c4)
  let c6 := min step (total - c0 - c1 - c2 - c3 - c4 - c5)
  let c7 := total - c0 - c1 - c2 - c3 - c4 - c5 - c6
  noRepeatFrom a b lo c0 &&
  noRepeatFrom a b (lo + c0) c1 &&
  noRepeatFrom a b (lo + c0 + c1) c2 &&
  noRepeatFrom a b (lo + c0 + c1 + c2) c3 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3) c4 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4) c5 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4 + c5) c6 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4 + c5 + c6) c7

private lemma noRepeatChunked_sound (a b lo hi : ℕ) (h : noRepeatChunked a b lo hi = true) :
    ∀ k, lo ≤ k → k < hi → splitEdge k ≠ (a, b) := by
  unfold noRepeatChunked at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro k hk1 hk2
  by_cases b0 : k < lo + min 80 (hi - lo)
  · exact noRepeatFrom_sound a b _ _ h0 k hk1 b0
  · by_cases b1 : k < lo + min 80 (hi - lo) + min 80 (hi - lo - min 80 (hi - lo))
    · exact noRepeatFrom_sound a b _ _ h1 k (by omega) b1
    · by_cases b2 : k < lo + min 80 (hi - lo) + min 80 (hi - lo - min 80 (hi - lo)) + min 80 (hi - lo - min 80 (hi - lo) - min 80 (hi - lo - min 80 (hi - lo)))
      · exact noRepeatFrom_sound a b _ _ h2 k (by omega) b2
      · by_cases b3 : k < lo + min 80 (hi - lo) + min 80 (hi - lo - min 80 (hi - lo)) + min 80 (hi - lo - min 80 (hi - lo) - min 80 (hi - lo - min 80 (hi - lo))) + min 80 (hi - lo - min 80 (hi - lo) - min 80 (hi - lo - min 80 (hi - lo)) - min 80 (hi - lo - min 80 (hi - lo) - min 80 (hi - lo - min 80 (hi - lo))))
        · exact noRepeatFrom_sound a b _ _ h3 k (by omega) b3
        · set c0 := min 80 (hi - lo)
          set c1 := min 80 (hi - lo - c0)
          set c2 := min 80 (hi - lo - c0 - c1)
          set c3 := min 80 (hi - lo - c0 - c1 - c2)
          set c4 := min 80 (hi - lo - c0 - c1 - c2 - c3)
          set c5 := min 80 (hi - lo - c0 - c1 - c2 - c3 - c4)
          set c6 := min 80 (hi - lo - c0 - c1 - c2 - c3 - c4 - c5)
          by_cases b4 : k < lo + c0 + c1 + c2 + c3 + c4
          · exact noRepeatFrom_sound a b _ _ h4 k (by omega) b4
          · by_cases b5 : k < lo + c0 + c1 + c2 + c3 + c4 + c5
            · exact noRepeatFrom_sound a b _ _ h5 k (by omega) b5
            · by_cases b6 : k < lo + c0 + c1 + c2 + c3 + c4 + c5 + c6
              · exact noRepeatFrom_sound a b _ _ h6 k (by omega) b6
              · exact noRepeatFrom_sound a b _ _ h7 k (by omega) (by omega)

private def stepOK (n : ℕ) : Bool :=
  let (a, b) := splitEdge n
  let (pa, pb) := splitEdge b
  Nat.blt a b &&
  Nat.blt b n &&
  (Nat.ble b 2 || (a == pa) || (a == pb)) &&
  noRepeatChunked a b (max 3 (b + 1)) n &&
  edgeOK a n &&
  edgeOK b n

private lemma stepOK_sound (n : ℕ) (h : stepOK n = true) :
    let (a, b) := splitEdge n
    a < b ∧ b < n ∧
    (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) ∧
    (∀ k, max 3 (b + 1) ≤ k → k < n → splitEdge k ≠ (a, b)) ∧
    edgePrime a n ∧ edgePrime b n := by
  unfold stepOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hab, hbn⟩, hpar⟩, hnr⟩, hea⟩, heb⟩
  refine ⟨hab, hbn, ?_, noRepeatChunked_sound _ _ _ _ hnr, edgePrime_of_edgeOK hea, edgePrime_of_edgeOK heb⟩
  rcases hpar with (hb2 | ha1) | ha2
  · exact Or.inl hb2
  · exact Or.inr (Or.inl ha1)
  · exact Or.inr (Or.inr ha2)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => stepOK lo && checkRange (lo + 1) count

private lemma checkRange_sound :
    ∀ (count lo : ℕ), checkRange lo count = true →
      ∀ n, lo ≤ n → n < lo + count → stepOK n = true
  | 0, _, _ => by intro n h1 h2; omega
  | count + 1, lo, h => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    intro n h1 h2
    by_cases hnl : n = lo
    · subst hnl; exact h.1
    · exact checkRange_sound count (lo + 1) h.2 n (by omega) (by omega)

private lemma chk_0 : checkRange 3 40 = true := by decide +kernel
private lemma chk_1 : checkRange 43 40 = true := by decide +kernel
private lemma chk_2 : checkRange 83 40 = true := by decide +kernel
private lemma chk_3 : checkRange 123 40 = true := by decide +kernel
private lemma chk_4 : checkRange 163 40 = true := by decide +kernel
private lemma chk_5 : checkRange 203 40 = true := by decide +kernel
private lemma chk_6 : checkRange 243 40 = true := by decide +kernel
private lemma chk_7 : checkRange 283 40 = true := by decide +kernel
private lemma chk_8 : checkRange 323 40 = true := by decide +kernel
private lemma chk_9 : checkRange 363 40 = true := by decide +kernel
private lemma chk_10 : checkRange 403 40 = true := by decide +kernel
private lemma chk_11 : checkRange 443 40 = true := by decide +kernel
private lemma chk_12 : checkRange 483 40 = true := by decide +kernel
private lemma chk_13 : checkRange 523 40 = true := by decide +kernel
private lemma chk_14 : checkRange 563 36 = true := by decide +kernel

private lemma all_steps_ok (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 599) : stepOK n = true := by
  by_cases c0 : n < 43
  · exact checkRange_sound 40 3 chk_0 n (by omega) (by omega)
  by_cases c1 : n < 83
  · exact checkRange_sound 40 43 chk_1 n (by omega) (by omega)
  by_cases c2 : n < 123
  · exact checkRange_sound 40 83 chk_2 n (by omega) (by omega)
  by_cases c3 : n < 163
  · exact checkRange_sound 40 123 chk_3 n (by omega) (by omega)
  by_cases c4 : n < 203
  · exact checkRange_sound 40 163 chk_4 n (by omega) (by omega)
  by_cases c5 : n < 243
  · exact checkRange_sound 40 203 chk_5 n (by omega) (by omega)
  by_cases c6 : n < 283
  · exact checkRange_sound 40 243 chk_6 n (by omega) (by omega)
  by_cases c7 : n < 323
  · exact checkRange_sound 40 283 chk_7 n (by omega) (by omega)
  by_cases c8 : n < 363
  · exact checkRange_sound 40 323 chk_8 n (by omega) (by omega)
  by_cases c9 : n < 403
  · exact checkRange_sound 40 363 chk_9 n (by omega) (by omega)
  by_cases c10 : n < 443
  · exact checkRange_sound 40 403 chk_10 n (by omega) (by omega)
  by_cases c11 : n < 483
  · exact checkRange_sound 40 443 chk_11 n (by omega) (by omega)
  by_cases c12 : n < 523
  · exact checkRange_sound 40 483 chk_12 n (by omega) (by omega)
  by_cases c13 : n < 563
  · exact checkRange_sound 40 523 chk_13 n (by omega) (by omega)
  by_cases c14 : n < 599
  · exact checkRange_sound 36 563 chk_14 n (by omega) (by omega)
  omega

private def State (n : ℕ) : Prop :=
  ∃ L : List ℕ,
    GoodCycle n L ∧
    ∀ a b, a < b → b < n →
      (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) →
      (∀ j, max 3 (b + 1) ≤ j → j < n → splitEdge j ≠ (a, b)) →
      hasEdge L a b

private lemma base_state : State 3 := by
  refine ⟨[0, 1, 2], ?_, ?_⟩
  · refine ⟨rfl, by decide, by decide, ?_⟩
    intro i hi
    have hlen : [0, 1, 2].length = 3 := rfl
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact edgePrime_of_edgeOK (by change isPrimeFast 3 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 11 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 5 = true; decide)
  · intro a b hab hbn _ _
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩

private lemma step_state (n : ℕ) (h3 : 3 ≤ n) (hlt : n < 599) (hs : State n) : State (n + 1) := by
  rcases hs with ⟨L, hG, hE⟩
  have hok := stepOK_sound n (all_steps_ok n h3 hlt)
  dsimp only at hok
  set a := (splitEdge n).1
  set b := (splitEdge n).2
  rcases hok with ⟨hab, hbn, hpar, hnr, hea, heb⟩
  have hlen : L.length = n := hG.1
  have hLpos : 0 < L.length := by omega
  have hedge_ab : hasEdge L a b := hE a b hab hbn hpar hnr
  rcases hedge_ab with ⟨i, hi, hab_case⟩
  let s := (i + 1) % L.length
  let L' := L.rotate s
  have hL'len : L'.length = n := by simp [L', List.length_rotate, hlen]
  have hL'G : GoodCycle n L' := GoodCycle_rotate hG s
  have hhead_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.headD 0 = M[0]'hM := by
    intro M hM
    cases M with
    | nil => simp at hM
    | cons hd tl => rfl
  have hlast_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.getLastD 0 = M[M.length - 1]'(by omega) := by
    intro M hM
    have hne : M ≠ [] := List.ne_nil_of_length_pos hM
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hhead_eq : L'.headD 0 = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
    rw [hhead_L' (by omega)]
    simp [L', s, List.getElem_rotate]
  have hlast_eq : L'.getLastD 0 = L[i]'hi := by
    rw [hlast_L' (by omega)]
    simp only [L', List.getElem_rotate, List.length_rotate, s]
    congr 1
    rw [Nat.add_mod_mod]
    have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
    rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hG_new : GoodCycle (n + 1) (n :: L') := by
    apply GoodCycle_cons hL'G (by omega)
    · rw [hhead_eq]
      rcases hab_case with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy]; exact edgePrime_symm heb
      · rw [hy]; exact edgePrime_symm hea
    · rw [hlast_eq]
      rcases hab_case with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]; exact hea
      · rw [hx]; exact heb
  have hget_last_new : (n :: L')[L'.length]'(by simp) = L'.getLastD 0 := by
    rw [hlast_L' (by omega)]
    have haux : ∀ (M : List ℕ) (hM : 0 < M.length),
        (n :: M)[M.length]'(by simp) = M[M.length - 1]'(by omega) := by
      intro M hM
      cases M with
      | nil => simp at hM
      | cons hd tl =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
    exact haux L' (by omega)
  have hget_next0_new : (n :: L')[(0 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'.headD 0 := by
    have hmod1 : (0 + 1) % (n :: L').length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [hmod1, List.getElem_cons_succ]
    rw [← hhead_L' (by omega)]
  have hget_nextlast_new : (n :: L')[(L'.length + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = n := by
    have hmod0 : (L'.length + 1) % (n :: L').length = 0 := by simp
    simp only [hmod0, List.getElem_cons_zero]
  refine ⟨n :: L', hG_new, ?_⟩
  intro p q hpq hqn hppar hpnr
  by_cases hq_eq : q = n
  · subst hq_eq
    have hp_ab : p = a ∨ p = b := by
      rcases hppar with hb2 | hp1 | hp2
      · omega
      · exact Or.inl hp1
      · exact Or.inr hp2
    rcases hab_case with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hp_ab with rfl | rfl
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
    · rcases hp_ab with rfl | rfl
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
  · have hq_lt : q < n := by omega
    have hpnr_old : ∀ j, max 3 (q + 1) ≤ j → j < n → splitEdge j ≠ (p, q) :=
      fun j hj1 hj2 => hpnr j hj1 (by omega)
    have hpq_ne_ab : splitEdge n ≠ (p, q) := hpnr n (by omega) (by omega)
    rcases hE p q hpq hq_lt hppar hpnr_old with ⟨k, hk, hpq_case⟩
    have hki : k ≠ i := by
      intro heq
      subst heq
      apply hpq_ne_ab
      apply Prod.ext
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
    let m := (k + L.length - s) % L.length
    have hm_lt : m < L.length := Nat.mod_lt _ hLpos
    have hm_add_s : (m + s) % L.length = k := by
      simp only [m]
      rw [Nat.mod_add_mod]
      have hs_lt : s < L.length := Nat.mod_lt _ hLpos
      have heq_m : k + L.length - s + s = k + L.length := by omega
      rw [heq_m, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hm_ne_last : m ≠ L.length - 1 := by
      intro hlast_m
      apply hki
      rw [← hm_add_s, hlast_m]
      simp only [s]
      rw [Nat.add_mod_mod]
      have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
      rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hm1_lt : m + 1 < L'.length := by omega
    have hval_m : L'[m]'(by omega) = L[k]'hk := by
      simp only [L', List.getElem_rotate]
      congr 1
    have hval_m1 : L'[m + 1]'hm1_lt = L[(k + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
      simp only [L', List.getElem_rotate]
      congr 1
      have : m + 1 + s = (m + s) + 1 := by omega
      rw [this, ← Nat.mod_add_mod, hm_add_s]
    refine ⟨m + 1, by simp; omega, ?_⟩
    have hmod_m : (m + 1 + 1) % (n :: L').length = m + 2 :=
      Nat.mod_eq_of_lt (by rw [List.length_cons]; omega)
    have hget1 : (n :: L')[m + 1]'(by simp; omega) = L'[m]'(by omega) :=
      List.getElem_cons_succ n L' m (by simp; omega)
    have hget2 : (n :: L')[(m + 1 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'[m + 1]'hm1_lt := by
      simp only [hmod_m, List.getElem_cons_succ]
    dsimp only
    rw [hget1, hget2, hval_m, hval_m1]
    exact hpq_case

private lemma state_all (n : ℕ) (h3 : 3 ≤ n) (hle : n ≤ 599) : State n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; exact base_state
    · exact step_state k (by omega) (by omega) (ih (by omega) (by omega))

private lemma exists_perm_of_goodCycle {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) - 1).Prime := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  let f : Fin n → Fin n := fun i =>
    ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hv : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Fin.val hij
    have := (List.Nodup.getElem_inj_iff hnd).mp hv
    exact Fin.ext this
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  have he := hedge i.val (by omega)
  simpa [edgePrime, f, Equiv.ofBijective_apply, hlen] using he

theorem solve : OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hgt hodd
  have hn_le : n ≤ 599 := by rcases hodd with ⟨k, rfl⟩; omega
  obtain ⟨L, hG, _⟩ := state_all n (by omega) hn_le
  exact exists_perm_of_goodCycle hG (by omega)

end CubeCycle229232

theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H1 := CubeCycle229232.solve
