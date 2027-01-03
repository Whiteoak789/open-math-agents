import OMAReductions.R_oeis_a340726_c2_R2
import Mathlib

-- Target step: oeis-a340726-c2.R2.H1
namespace OMA.P_oeis_a340726_c2_R2_H1

def ld (S : Multiset (ℤ × ℤ)) (k : ℤ) : ℤ :=
  (S.map fun I => if I.1 ≤ k ∧ k < I.2 then I.2 - I.1 else 0).sum

def Prof (S : Multiset (ℤ × ℤ)) (V A : ℤ) : Prop :=
  ∀ k : ℤ, ld S k = if 0 ≤ k ∧ k < V then A else 0

def Rz (n p q : ℕ) : Prop :=
  ∃ S : Multiset (ℤ × ℤ), Multiset.card S = n ∧ (∀ I ∈ S, I.1 ≤ I.2) ∧ Prof S p q

def Bd (n p q : ℕ) : Prop :=
  p ≤ Nat.fib (n+1) ∧ q ≤ Nat.fib (n+1) ∧ p + q ≤ Nat.fib (n+2)

def Good (n p q : ℕ) : Prop := Bd n p q ∧ (Rz n p q ∨ Bd n (2*p) (2*q))

lemma ld_cons (I : ℤ × ℤ) (S : Multiset (ℤ × ℤ)) (k : ℤ) :
    ld (I ::ₘ S) k = (if I.1 ≤ k ∧ k < I.2 then I.2 - I.1 else 0) + ld S k := by
  simp [ld]

lemma ld_add (S T : Multiset (ℤ × ℤ)) (k : ℤ) : ld (S + T) k = ld S k + ld T k := by
  simp [ld]

lemma ld_zero (S : Multiset (ℤ × ℤ)) (k : ℤ) (h : ∀ I ∈ S, ¬ (I.1 ≤ k ∧ k < I.2)) :
    ld S k = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨J, hJ, rfl⟩ := Multiset.mem_map.mp ha
  exact if_neg (h J hJ)

lemma ld_nonneg (S : Multiset (ℤ × ℤ)) (h : ∀ I ∈ S, I.1 ≤ I.2) (k : ℤ) : 0 ≤ ld S k := by
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨J, hJ, rfl⟩ := Multiset.mem_map.mp ha
  have := h J hJ
  split_ifs <;> omega

lemma le_ld (S : Multiset (ℤ × ℤ)) (h : ∀ I ∈ S, I.1 ≤ I.2) (I : ℤ × ℤ) (hI : I ∈ S)
    (k : ℤ) (h1 : I.1 ≤ k) (h2 : k < I.2) : I.2 - I.1 ≤ ld S k := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hI
  rw [ld_cons, if_pos ⟨h1, h2⟩]
  have := ld_nonneg T (fun J hJ => h J (Multiset.mem_cons_of_mem hJ)) k
  omega

lemma ld_shift (S : Multiset (ℤ × ℤ)) (c k : ℤ) :
    ld (S.map fun I => (I.1 + c, I.2 + c)) k = ld S (k - c) := by
  unfold ld
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun I _ => ?_
  simp only [Function.comp]
  split_ifs <;> omega

lemma ld_scale (S : Multiset (ℤ × ℤ)) (c k : ℤ) (hc : 0 < c) :
    ld (S.map fun I => (c * I.1, c * I.2)) k = c * ld S (k / c) := by
  unfold ld
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun I _ => ?_
  have e : (c * I.1 ≤ k ∧ k < c * I.2) ↔ (I.1 ≤ k / c ∧ k / c < I.2) := by
    rw [Int.le_ediv_iff_mul_le hc, Int.ediv_lt_iff_lt_mul hc, mul_comm c, mul_comm c]
  simp only [Function.comp, e]
  split_ifs <;> ring

lemma Prof_scale (S : Multiset (ℤ × ℤ)) (V A c : ℤ) (h : Prof S V A) (hc : 0 < c) :
    Prof (S.map fun I => (c * I.1, c * I.2)) (c * V) (c * A) := by
  intro k
  have e : (0 ≤ k / c ∧ k / c < V) ↔ (0 ≤ k ∧ k < c * V) := by
    rw [Int.le_ediv_iff_mul_le hc, Int.ediv_lt_iff_lt_mul hc, zero_mul, mul_comm V]
  rw [ld_scale S c k hc, h]
  simp only [e]
  split_ifs <;> ring

lemma Rz_one (m : ℕ) : Rz (m+1) 1 1 := by
  refine ⟨(0, 1) ::ₘ Multiset.replicate m (0, 0), by simp, ?_, ?_⟩
  · intro I hI
    rcases Multiset.mem_cons.mp hI with rfl | h
    · norm_num
    · rw [Multiset.eq_of_mem_replicate h]
  · intro k
    have hz : ld (Multiset.replicate m (0, 0)) k = 0 := by
      apply ld_zero
      intro I hI
      rw [Multiset.eq_of_mem_replicate hI]
      dsimp only
      omega
    rw [ld_cons, hz]
    dsimp only
    push_cast
    split_ifs <;> omega

lemma Rz_par (m p q : ℕ) (h : Rz m p q) : Rz (m+1) p (p+q) := by
  obtain ⟨S, hc, ho, hp⟩ := h
  refine ⟨(0, (p:ℤ)) ::ₘ S, by simp [hc], ?_, ?_⟩
  · intro I hI
    rcases Multiset.mem_cons.mp hI with rfl | h
    · exact Int.natCast_nonneg p
    · exact ho I h
  · intro k
    rw [ld_cons, hp k]
    dsimp only
    push_cast
    split_ifs <;> omega

lemma Rz_ser1 (m p q : ℕ) (h : Rz m p q) : Rz (m+1) (p+q) q := by
  obtain ⟨S, hc, ho, hp⟩ := h
  refine ⟨((p:ℤ), (p:ℤ) + q) ::ₘ S, by simp [hc], ?_, ?_⟩
  · intro I hI
    rcases Multiset.mem_cons.mp hI with rfl | h
    · dsimp only
      omega
    · exact ho I h
  · intro k
    rw [ld_cons, hp k]
    dsimp only
    push_cast
    split_ifs <;> omega

lemma Rz_ser (n1 n2 p1 q1 p2 q2 : ℕ) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h1 : Rz n1 p1 q1) (h2 : Rz n2 p2 q2) : Rz (n1+n2) (p1*q2 + p2*q1) (q1*q2) := by
  obtain ⟨S, hc, ho, hp⟩ := h1
  obtain ⟨T, hc', ho', hp'⟩ := h2
  have z1 : (0:ℤ) < q1 := by exact_mod_cast hq1
  have z2 : (0:ℤ) < q2 := by exact_mod_cast hq2
  have a := Prof_scale S _ _ _ hp z2
  have b := Prof_scale T _ _ _ hp' z1
  refine ⟨(S.map fun I => ((q2:ℤ) * I.1, (q2:ℤ) * I.2)) +
    ((T.map fun I => ((q1:ℤ) * I.1, (q1:ℤ) * I.2)).map fun I =>
      (I.1 + (q2:ℤ) * p1, I.2 + (q2:ℤ) * p1)), by simp [hc, hc'], ?_, ?_⟩
  · intro I hI
    rcases Multiset.mem_add.mp hI with h | h
    · obtain ⟨J, hJ, rfl⟩ := Multiset.mem_map.mp h
      exact mul_le_mul_of_nonneg_left (ho J hJ) z2.le
    · obtain ⟨J, hJ, rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.mp hJ
      have := mul_le_mul_of_nonneg_left (ho' K hK) z1.le
      dsimp only
      omega
  · intro k
    rw [ld_add, ld_shift, a, b]
    have e1 : (((p1*q2 + p2*q1 : ℕ)) : ℤ) = (q2:ℤ) * p1 + (q1:ℤ) * p2 := by
      push_cast; ring
    have e2 : (((q1*q2 : ℕ)) : ℤ) = (q2:ℤ) * q1 := by push_cast; ring
    have e3 : (q1:ℤ) * q2 = (q2:ℤ) * q1 := mul_comm _ _
    have n1' : (0:ℤ) ≤ (q2:ℤ) * p1 := by positivity
    have n2' : (0:ℤ) ≤ (q1:ℤ) * p2 := by positivity
    rw [e1, e2, e3]
    split_ifs <;> omega

lemma bil0 (a b c d p1 q1 p2 q2 : ℕ) (hq1 : q1 ≤ b) (hs1 : p1 + q1 ≤ a + b)
    (hp2 : p2 ≤ d) (hs2 : p2 + q2 ≤ c + d) (hcd : c ≤ d) (hpq : p1 ≤ q1) :
    p1*q2 + p2*q1 ≤ a*c + b*d := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hpq
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hcd
  calc p1*q2 + p2*(p1+e) = p1*(p2+q2) + e*p2 := by ring
    _ ≤ p1*(c+(c+f)) + e*(c+f) := by gcongr
    _ = c*(p1+(p1+e)) + f*(p1+e) := by ring
    _ ≤ c*(a+b) + f*b := by gcongr
    _ = a*c + b*(c+f) := by ring

lemma Bd_ser (n1 n2 p1 q1 p2 q2 : ℕ) (h1 : Bd n1 p1 q1) (h2 : Bd n2 p2 q2) :
    Bd (n1+n2) (p1*q2 + p2*q1) (q1*q2) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  have m1 : Nat.fib n1 ≤ Nat.fib (n1+1) := Nat.fib_le_fib_succ
  have m2 : Nat.fib n2 ≤ Nat.fib (n2+1) := Nat.fib_le_fib_succ
  have f1 : Nat.fib (n1+2) = Nat.fib n1 + Nat.fib (n1+1) := Nat.fib_add_two
  have f2 : Nat.fib (n2+2) = Nat.fib n2 + Nat.fib (n2+1) := Nat.fib_add_two
  have s1 : p1 + q1 ≤ Nat.fib n1 + Nat.fib (n1+1) := by omega
  have s2 : p2 + q2 ≤ Nat.fib n2 + Nat.fib (n2+1) := by omega
  have e1 : Nat.fib (n1+n2+1) =
      Nat.fib n1 * Nat.fib n2 + Nat.fib (n1+1) * Nat.fib (n2+1) := Nat.fib_add n1 n2
  have e2 : Nat.fib (n1+n2+2) =
      Nat.fib n1 * Nat.fib (n2+1) + Nat.fib (n1+1) * Nat.fib (n2+2) := Nat.fib_add n1 (n2+1)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    rcases le_total p1 q1 with h | h
    · exact bil0 _ _ _ _ _ _ _ _ a2 s1 b1 s2 m2 h
    · have := bil0 (Nat.fib n1) (Nat.fib (n1+1)) (Nat.fib n2) (Nat.fib (n2+1)) q1 p1 q2 p2
        a1 (by omega) b2 (by omega) m2 h
      have e : p1*q2 + p2*q1 = q1*p2 + q2*p1 := by ring
      omega
  · rw [e1]
    exact le_trans (Nat.mul_le_mul a2 b2) (Nat.le_add_left _ _)
  · rw [e2, f2]
    calc p1*q2 + p2*q1 + q1*q2 = q2*(p1+q1) + p2*q1 := by ring
      _ ≤ q2*(Nat.fib n1 + Nat.fib (n1+1)) + p2*Nat.fib (n1+1) := by gcongr
      _ = Nat.fib n1 * q2 + Nat.fib (n1+1) * (p2+q2) := by ring
      _ ≤ Nat.fib n1 * Nat.fib (n2+1) +
          Nat.fib (n1+1) * (Nat.fib n2 + Nat.fib (n2+1)) := by gcongr

lemma Bd_mono (n p q p' q' : ℕ) (h : Bd n p q) (hp : p' ≤ p) (hq : q' ≤ q) : Bd n p' q' := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by omega, by omega, by omega⟩

lemma Bd_par (m p q : ℕ) (h : Bd m p q) : Bd (m+1) p (p+q) := by
  obtain ⟨a, b, c⟩ := h
  have e : Nat.fib (m+1+2) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
  have mono : Nat.fib (m+1) ≤ Nat.fib (m+2) := Nat.fib_le_fib_succ
  have e' : Nat.fib (m+1+1) = Nat.fib (m+2) := rfl
  exact ⟨by omega, by omega, by omega⟩

lemma combine (n1 n2 g1 p1 q1 g2 p2 q2 : ℕ) (hg1 : 0 < g1) (hp1 : 0 < p1) (hq1 : 0 < q1)
    (hq2 : 0 < q2) (hA : g1*q1 = g2*q2) (G1 : Good n1 p1 q1) (G2 : Good n2 p2 q2) :
    ∃ g p q : ℕ, 0 < g ∧ 0 < p ∧ 0 < q ∧ g1*p1 + g2*p2 = g*p ∧ g1*q1 = g*q ∧
      Nat.Coprime p q ∧ Good (n1+n2) p q := by
  have hd0 : 0 < Nat.gcd q1 q2 := Nat.gcd_pos_of_pos_left _ hq1
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, Nat.Coprime a b ∧ q1 = a * Nat.gcd q1 q2 ∧
      q2 = b * Nat.gcd q1 q2 :=
    ⟨q1 / Nat.gcd q1 q2, q2 / Nat.gcd q1 q2, Nat.coprime_div_gcd_div_gcd hd0,
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩
  generalize Nat.gcd q1 q2 = d at hd0 ha hb
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hb; omega)
  have h1 : g1 * a = g2 * b := by
    apply Nat.eq_of_mul_eq_mul_right hd0
    rw [mul_assoc, mul_assoc, ← ha, ← hb]
    exact hA
  obtain ⟨t, ht⟩ : b ∣ g1 :=
    hab.symm.dvd_of_dvd_mul_right ⟨g2, by rw [h1, mul_comm]⟩
  have ht2 : g2 = a * t := by
    apply Nat.eq_of_mul_eq_mul_right hb0
    rw [← h1, ht]
    ring
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at ht; omega)
  have hP0 : 0 < b*p1 + a*p2 := Nat.add_pos_left (Nat.mul_pos hb0 hp1) _
  have hQ0 : 0 < a*b*d := Nat.mul_pos (Nat.mul_pos ha0 hb0) hd0
  have hh0 : 0 < Nat.gcd (b*p1 + a*p2) (a*b*d) := Nat.gcd_pos_of_pos_left _ hP0
  obtain ⟨p, q, hco, hP, hQ⟩ : ∃ p q, Nat.Coprime p q ∧
      b*p1 + a*p2 = p * Nat.gcd (b*p1 + a*p2) (a*b*d) ∧
      a*b*d = q * Nat.gcd (b*p1 + a*p2) (a*b*d) :=
    ⟨_, _, Nat.coprime_div_gcd_div_gcd hh0,
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩
  generalize Nat.gcd (b*p1 + a*p2) (a*b*d) = h at hh0 hP hQ
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hP; omega)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hQ; omega)
  have E1 : (d*h)*p = p1*q2 + p2*q1 := by
    calc (d*h)*p = d * (p*h) := by ring
      _ = d * (b*p1 + a*p2) := by rw [← hP]
      _ = p1*(b*d) + p2*(a*d) := by ring
      _ = p1*q2 + p2*q1 := by rw [← ha, ← hb]
  have E2 : (d*h)*q = q1*q2 := by
    calc (d*h)*q = d * (q*h) := by ring
      _ = d * (a*b*d) := by rw [← hQ]
      _ = (a*d)*(b*d) := by ring
      _ = q1*q2 := by rw [← ha, ← hb]
  have hm : 0 < d*h := Nat.mul_pos hd0 hh0
  have B := Bd_ser _ _ _ _ _ _ G1.1 G2.1
  rw [← E1, ← E2] at B
  refine ⟨t*h, p, q, Nat.mul_pos ht0 hh0, hp0, hq0, ?_, ?_, hco, ?_, ?_⟩
  · calc g1*p1 + g2*p2 = t * (b*p1 + a*p2) := by rw [ht, ht2]; ring
      _ = t*h*p := by rw [hP]; ring
  · calc g1*q1 = b*t*(a*d) := by rw [← ht, ← ha]
      _ = t * (a*b*d) := by ring
      _ = t*h*q := by rw [hQ]; ring
  · exact Bd_mono _ _ _ _ _ B (Nat.le_mul_of_pos_left _ hm) (Nat.le_mul_of_pos_left _ hm)
  · by_cases hm1 : d*h = 1
    · rw [hm1, one_mul] at E1 E2
      rcases G1.2 with r1 | b1
      · rcases G2.2 with r2 | b2
        · left
          rw [E1, E2]
          exact Rz_ser _ _ _ _ _ _ hq1 hq2 r1 r2
        · right
          have C := Bd_ser _ _ _ _ _ _ G1.1 b2
          have x1 : p1*(2*q2) + (2*p2)*q1 = 2*p := by rw [E1]; ring
          have x2 : q1*(2*q2) = 2*q := by rw [E2]; ring
          rwa [x1, x2] at C
      · right
        have C := Bd_ser _ _ _ _ _ _ b1 G2.1
        have x1 : (2*p1)*q2 + p2*(2*q1) = 2*p := by rw [E1]; ring
        have x2 : (2*q1)*q2 = 2*q := by rw [E2]; ring
        rwa [x1, x2] at C
    · right
      have h2 : 2 ≤ d*h := by omega
      exact Bd_mono _ _ _ _ _ B (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h2)

lemma key : ∀ (n : ℕ) (S : Multiset (ℤ × ℤ)), Multiset.card S = n → ∀ V A : ℕ, 0 < V → 0 < A →
    (∀ I ∈ S, I.1 ≤ I.2) → (∀ I ∈ S, ∀ J ∈ S, I.1 < J.1 → J.1 < I.2 → J.2 ≤ I.2) →
    Prof S V A → ∃ g p q : ℕ, 0 < g ∧ 0 < p ∧ 0 < q ∧ V = g*p ∧ A = g*q ∧
      Nat.Coprime p q ∧ Good n p q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn V A hV hA ho hlam hS
    by_cases hfull : ((0:ℤ), (V:ℤ)) ∈ S
    · obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hfull
      rw [Multiset.card_cons] at hn
      subst hn
      have hTo : ∀ I ∈ T, I.1 ≤ I.2 := fun I hI => ho I (Multiset.mem_cons_of_mem hI)
      have hT : Prof T V ((A:ℤ) - V) := by
        intro k
        have := hS k
        rw [ld_cons] at this
        dsimp only at this
        split_ifs at this ⊢ <;> omega
      have hle : V ≤ A := by
        have := ld_nonneg T hTo 0
        rw [hT 0, if_pos ⟨le_rfl, by omega⟩] at this
        omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · have f3 : Nat.fib 3 ≤ Nat.fib (Multiset.card T + 1 + 2) := Nat.fib_mono (by omega)
        have f2 : Nat.fib 3 = 2 := by decide
        have f1 : 0 < Nat.fib (Multiset.card T + 1 + 1) := Nat.fib_pos.mpr (by omega)
        refine ⟨V, 1, 1, hV, one_pos, one_pos, by omega, by omega, Nat.coprime_one_left 1,
          ⟨by omega, by omega, by omega⟩, Or.inl (Rz_one _)⟩
      · have hT' : Prof T V ((A - V : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; exact hT
        obtain ⟨g, p, q, hg, hp, hq, hVg, hAg, hco, hG⟩ :=
          ih (Multiset.card T) (by omega) T rfl V (A - V) hV (by omega) hTo
            (fun I hI J hJ => hlam I (Multiset.mem_cons_of_mem hI) J (Multiset.mem_cons_of_mem hJ))
            hT'
        refine ⟨g, p, p+q, hg, hp, by omega, hVg, by rw [mul_add]; omega,
          Nat.coprime_self_add_right.mpr hco, Bd_par _ _ _ hG.1, ?_⟩
        rcases hG.2 with r | b
        · exact Or.inl (Rz_par _ _ _ r)
        · right
          have := Bd_par _ _ _ b
          rwa [← mul_add] at this
    · have hsupp : ∀ I ∈ S, I.1 < I.2 → 0 ≤ I.1 ∧ I.2 ≤ V := by
        intro I hI hlt
        have a := le_ld S ho I hI I.1 le_rfl hlt
        have b := le_ld S ho I hI (I.2 - 1) (by omega) (by omega)
        rw [hS] at a b
        split_ifs at a b <;> omega
      have hex : ∃ I ∈ S, I.1 ≤ 0 ∧ 0 < I.2 := by
        by_contra hne
        have z : ld S 0 = 0 := ld_zero S 0 (fun I hI h => hne ⟨I, hI, h⟩)
        rw [hS 0, if_pos ⟨le_rfl, by omega⟩] at z
        omega
      obtain ⟨I0, hI0, h0⟩ := hex
      obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
        (S.toFinset.filter fun I => I.1 ≤ 0 ∧ 0 < I.2) Prod.snd
        ⟨I0, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hI0, h0⟩⟩
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hJ
      obtain ⟨hJS, hJ1, hJ2⟩ := hJ
      have hJs := hsupp J hJS (by omega)
      have hJ0 : J.1 = 0 := by omega
      have hJV : J.2 ≠ (V:ℤ) := by
        intro h
        apply hfull
        have : J = ((0:ℤ), (V:ℤ)) := Prod.ext hJ0 h
        rwa [this] at hJS
      obtain ⟨c, hc⟩ : ∃ c : ℕ, J.2 = (c:ℤ) := ⟨J.2.toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcV : c < V := by omega
      have hcut : ∀ I ∈ S, ¬ I.2 ≤ (c:ℤ) → (c:ℤ) ≤ I.1 := by
        intro I hI h2
        by_contra h1
        have hs := hsupp I hI (by omega)
        by_cases hz : I.1 ≤ 0
        · have := hmax I (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hI, hz, by omega⟩)
          omega
        · have := hlam J hJS I hI (by omega) (by omega)
          omega
      let S1 := S.filter fun I => I.2 ≤ (c:ℤ)
      let S2 := S.filter fun I => ¬ I.2 ≤ (c:ℤ)
      have hsum : S1 + S2 = S := Multiset.filter_add_not _ _
      have hsplit : ∀ k, ld S1 k + ld S2 k = ld S k := by
        intro k
        rw [← ld_add, hsum]
      have z1 : ∀ k : ℤ, (c:ℤ) ≤ k → ld S1 k = 0 := by
        intro k hk
        apply ld_zero
        intro I hI h
        have := (Multiset.mem_filter.mp hI).2
        omega
      have z2 : ∀ k : ℤ, k < (c:ℤ) → ld S2 k = 0 := by
        intro k hk
        apply ld_zero
        intro I hI h
        have m := Multiset.mem_filter.mp hI
        have := hcut I m.1 m.2
        omega
      have P1 : Prof S1 c A := by
        intro k
        by_cases hk : k < (c:ℤ)
        · have a := hsplit k
          rw [z2 k hk, hS k] at a
          split_ifs at a ⊢ <;> omega
        · rw [z1 k (by omega), if_neg (by omega)]
      let S3 := S2.map fun I => (I.1 + (-(c:ℤ)), I.2 + (-(c:ℤ)))
      have P2 : Prof S3 ((V - c : ℕ) : ℤ) A := by
        intro k
        show ld (S2.map fun I => (I.1 + (-(c:ℤ)), I.2 + (-(c:ℤ)))) k = _
        rw [ld_shift, sub_neg_eq_add]
        by_cases hk : 0 ≤ k
        · have a := hsplit (k + c)
          rw [z1 (k+c) (by omega), hS] at a
          split_ifs at a ⊢ <;> omega
        · rw [z2 (k+c) (by omega), if_neg (by omega)]
      have n1 : 0 < Multiset.card S1 := by
        rw [Multiset.card_pos]
        intro h
        have a := P1 0
        rw [h, if_pos ⟨le_rfl, by omega⟩] at a
        simp [ld] at a
        omega
      have n2 : 0 < Multiset.card S3 := by
        rw [Multiset.card_pos]
        intro h
        have a := P2 0
        rw [h, if_pos ⟨le_rfl, by omega⟩] at a
        simp [ld] at a
        omega
      have hcard : Multiset.card S1 + Multiset.card S3 = n := by
        have e : Multiset.card S3 = Multiset.card S2 := Multiset.card_map _ _
        rw [e, ← Multiset.card_add, hsum, hn]
      have o3 : ∀ I ∈ S3, I.1 ≤ I.2 := by
        intro I hI
        obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.mp hI
        have := ho K (Multiset.mem_filter.mp hK).1
        dsimp only
        omega
      have l3 : ∀ I ∈ S3, ∀ K ∈ S3, I.1 < K.1 → K.1 < I.2 → K.2 ≤ I.2 := by
        intro I hI K hK h1 h2
        obtain ⟨I', hI', rfl⟩ := Multiset.mem_map.mp hI
        obtain ⟨K', hK', rfl⟩ := Multiset.mem_map.mp hK
        dsimp only at h1 h2 ⊢
        have := hlam I' (Multiset.mem_filter.mp hI').1 K' (Multiset.mem_filter.mp hK').1
          (by omega) (by omega)
        omega
      obtain ⟨g1, p1, q1, hg1, hp1, hq1, hV1, hA1, _, G1⟩ :=
        ih (Multiset.card S1) (by omega) S1 rfl c A hc0 hA
          (fun I hI => ho I (Multiset.mem_filter.mp hI).1)
          (fun I hI K hK => hlam I (Multiset.mem_filter.mp hI).1 K (Multiset.mem_filter.mp hK).1)
          P1
      obtain ⟨g2, p2, q2, _, _, hq2, hV2, hA2, _, G2⟩ :=
        ih (Multiset.card S3) (by omega) S3 rfl (V - c) A (by omega) hA o3 l3 P2
      obtain ⟨g, p, q, hg, hp, hq, e1, e2, hco, hG⟩ :=
        combine _ _ _ _ _ _ _ _ hg1 hp1 hq1 hq2 (hA1.symm.trans hA2) G1 G2
      rw [hcard] at hG
      exact ⟨g, p, q, hg, hp, hq, by omega, by omega, hco, hG⟩

lemma chain (n : ℕ) (hn : 1 ≤ n) :
    Rz n (Nat.fib (n+1)) (Nat.fib n) ∧ Rz n (Nat.fib n) (Nat.fib (n+1)) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨Rz_one 0, Rz_one 0⟩
  | succ n _ ih =>
    have e : Nat.fib (n+1+1) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    constructor
    · rw [e]
      exact Rz_ser1 _ _ _ ih.2
    · rw [e, add_comm (Nat.fib n)]
      exact Rz_par _ _ _ ih.1

lemma enum (S : Multiset (ℤ × ℤ)) (n : ℕ) (h : Multiset.card S = n) :
    ∃ f : Fin n → ℤ × ℤ, Finset.univ.val.map f = S := by
  rw [← Multiset.length_toList] at h
  subst h
  refine ⟨S.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

end OMA.P_oeis_a340726_c2_R2_H1

open OMA.P_oeis_a340726_c2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a340726_c2_R2.H1 := by
  unfold OMA.R_oeis_a340726_c2_R2.H1
  intro n V A hn hV hA _ x y hxy hload hlam
  have hS : Prof (Finset.univ.val.map fun i => (x i, y i)) V A := by
    intro k
    rw [← hload k]
    unfold ld
    rw [Multiset.map_map]
    rfl
  have ho : ∀ I ∈ Finset.univ.val.map (fun i => (x i, y i)), I.1 ≤ I.2 := by
    intro I hI
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
    exact hxy i
  have hl : ∀ I ∈ Finset.univ.val.map (fun i => (x i, y i)),
      ∀ J ∈ Finset.univ.val.map (fun i => (x i, y i)),
      I.1 < J.1 → J.1 < I.2 → J.2 ≤ I.2 := by
    intro I hI J hJ
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hJ
    exact hlam i j
  obtain ⟨g, p, q, hg, hp, hq, hVg, hAg, hco, _, hor⟩ :=
    key n _ (by simp) V A hV hA ho hl hS
  have hgcd : Nat.gcd V A = g := by
    rw [hVg, hAg, Nat.gcd_mul_left, hco.gcd_eq_one, mul_one]
  have dV : V / Nat.gcd V A = p := by
    rw [hgcd, hVg, Nat.mul_div_cancel_left _ hg]
  have dA : A / Nat.gcd V A = q := by
    rw [hgcd, hAg, Nat.mul_div_cancel_left _ hg]
  rw [dV, dA]
  obtain ⟨W, B, hW, hB, hc, hle, hr⟩ : ∃ W B : ℕ, 0 < W ∧ 0 < B ∧ Nat.Coprime W B ∧
      p*q ≤ W*B ∧ Rz n W B := by
    rcases hor with hr | ⟨h2p, h2q, _⟩
    · exact ⟨p, q, hp, hq, hco, le_rfl, hr⟩
    · refine ⟨Nat.fib (n+1), Nat.fib n, Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega),
        (Nat.fib_coprime_fib_succ n).symm, ?_, (chain n hn).1⟩
      have h3 : Nat.fib (n+1) ≤ 2 * Nat.fib n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
        have e : Nat.fib (m+1+1) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
        have mono : Nat.fib m ≤ Nat.fib (m+1) := Nat.fib_le_fib_succ
        omega
      have h4 : (2*p)*(2*q) ≤ Nat.fib (n+1) * (2 * Nat.fib n) :=
        Nat.mul_le_mul h2p (h2q.trans h3)
      have e1 : (2*p)*(2*q) = 4*(p*q) := by ring
      have e2 : Nat.fib (n+1) * (2 * Nat.fib n) = 2 * (Nat.fib (n+1) * Nat.fib n) := by ring
      omega
  obtain ⟨S, hcard, _, hP⟩ := hr
  obtain ⟨f, hf⟩ := enum S n hcard
  refine ⟨W, B, fun i => (f i).1, fun i => (f i).2, hW, hB, hc, hle, fun k => ?_⟩
  rw [← hP k]
  unfold ld
  rw [← hf, Multiset.map_map]
  rfl
