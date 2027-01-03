import OMAReductions.R_oeis_a103783_R1_H2_R1_H2_R1

-- Step oeis-a103783.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Witnesses for 10 < k ≤ 20 of the strong conjecture of OEIS A103783 (https://oeis.org/A103783).

namespace OMA.P_oeis_a103783_R1_H2_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a293979.R1.H1.R1.H1.R1.H2.lean#L9-L131 (via LTS Wiki)
-- Credit: @koganei (https://github.com/lefttosolve2/open-math-agents/pull/391547)
/-- `powModF f b e m = b ^ e % m` once `e < 2 ^ f` (binary exponentiation with fuel). -/
def powModF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then powModF f (b * b % m) (e / 2) m * b % m
    else powModF f (b * b % m) (e / 2) m

theorem powModF_eq (f b e m : ℕ) (h : e < 2 ^ f) : powModF f b e m = b ^ e % m := by
  induction f generalizing b e with
  | zero =>
    have he : e = 0 := by simpa using h
    subst he
    simp [powModF]
  | succ f ih =>
    have hlt : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    have key : powModF f (b * b % m) (e / 2) m = b ^ (2 * (e / 2)) % m := by
      rw [ih _ _ hlt, ← Nat.pow_mod, pow_mul, sq]
    simp only [powModF]
    split_ifs with h0 h1
    · subst h0
      simp
    · rw [key, Nat.mod_mul_mod, ← pow_succ]
      congr 2
      omega
    · rw [key]
      congr 2
      omega

/-- Product of `q ^ e` over a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | t :: ts => t.1 ^ t.2 * prodF ts

theorem exists_mem_of_dvd_prodF {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), q ∣ prodF fs → ∃ t ∈ fs, q ∣ t.1
  | [], h => by
    have := Nat.le_of_dvd one_pos h
    have := hq.two_le
    omega
  | t :: ts, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact ⟨t, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨u, hu, hu'⟩ := exists_mem_of_dvd_prodF hq ts h1
      exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩

theorem dvd_prodF_of_mem : ∀ fs : List (ℕ × ℕ), ∀ t ∈ fs, 0 < t.2 → t.1 ∣ prodF fs
  | [], t, ht, _ => absurd ht List.not_mem_nil
  | u :: us, t, ht, hpos => by
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Dvd.dvd.mul_right (dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hpos)) _
    · exact Dvd.dvd.mul_left (dvd_prodF_of_mem us t ht' hpos) _

/-- Fuel large enough for every exponent used below (numbers stay below `2 ^ 512`). -/
def pm (b e m : ℕ) : ℕ := powModF 512 b e m

/-- A Pratt certificate `(p, a, [(q, e), ...])`: `p - 1 = ∏ q ^ e`, `a ^ (p - 1) ≡ 1` and
`a ^ ((p - 1) / q) ≢ 1 (mod p)` for every listed `q`; each `q` must have its own certificate. -/
def certOK (P : List ℕ) (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ c.1) && decide (c.1 < 2 ^ 512) && prodF c.2.2 == c.1 - 1 &&
    pm c.2.1 (c.1 - 1) c.1 == 1 &&
    c.2.2.all (fun t => decide (0 < t.2) && P.contains t.1 && pm c.2.1 ((c.1 - 1) / t.1) c.1 != 1)

theorem certs_sound (C : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : C.all (certOK (C.map Prod.fst)) = true) : ∀ p ∈ C.map Prod.fst, p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have hok := List.all_eq_true.mp h c hc
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq, List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := hok
  have hpm : ∀ e, e ≤ c.1 - 1 → pm c.2.1 e c.1 = c.2.1 ^ e % c.1 := fun e he =>
    powModF_eq _ _ _ _ (by omega)
  apply lucas_primality c.1 (c.2.1 : ZMod c.1)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← hpm _ le_rfl, hpow, Nat.cast_one]
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨t, ht, hqt⟩ := exists_mem_of_dvd_prodF hq _ hqd
    obtain ⟨⟨htpos, htmem⟩, htpow⟩ := hall t ht
    have hdiv : t.1 ∣ c.1 - 1 := hprod ▸ dvd_prodF_of_mem _ t ht htpos
    have hlt : t.1 < c.1 := by
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    have htp : t.1.Prime := ih t.1 hlt htmem
    have hqeq : q = t.1 := (Nat.prime_dvd_prime_iff_eq hq htp).mp hqt
    subst hqeq
    intro heq
    apply htpow
    rw [hpm _ (Nat.div_le_self _ _)]
    have h1 : ((c.2.1 ^ ((c.1 - 1) / t.1) : ℕ) : ZMod c.1) = ((1 : ℕ) : ZMod c.1) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact heq
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h1]
    exact Nat.mod_eq_of_lt (by omega)

/-- A composite certificate for `m`: either `gcd m P` is a proper divisor, or a witness `(m, d)`. -/
def compOK (PR : ℕ) (W : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  (decide (1 < Nat.gcd m PR) && decide (Nat.gcd m PR < m)) ||
    W.any (fun w => w.1 == m && decide (1 < w.2) && decide (w.2 < m) && m % w.2 == 0)

theorem not_prime_of_compOK {PR : ℕ} {W : List (ℕ × ℕ)} {m : ℕ} (h : compOK PR W m = true) :
    ¬ m.Prime := by
  intro hp
  simp only [compOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨w, -, ⟨⟨rfl, h1⟩, h2⟩, h3⟩
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m PR) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def gapOK (PR : ℕ) (W : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (List.range (v - u - 1)).all (fun i => compOK PR W (u + 1 + i))

theorem gap_sound {PR : ℕ} {W : List (ℕ × ℕ)} {u v : ℕ} (h : gapOK PR W u v = true) :
    ∀ m, u < m → m < v → ¬ m.Prime := by
  intro m h1 h2
  have := List.all_eq_true.mp h (m - u - 1) (List.mem_range.mpr (by omega))
  rw [show u + 1 + (m - u - 1) = m by omega] at this
  exact not_prime_of_compOK this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
def C0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (17, 3, [(2, 4)]),
  (19, 2, [(2, 1), (3, 2)]),
  (23, 5, [(2, 1), (11, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (37, 2, [(2, 2), (3, 2)]),
  (41, 6, [(2, 3), (5, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (59, 2, [(2, 1), (29, 1)]),
  (61, 2, [(2, 2), (3, 1), (5, 1)]),
  (71, 7, [(2, 1), (5, 1), (7, 1)]),
  (73, 5, [(2, 3), (3, 2)]),
  (79, 3, [(2, 1), (3, 1), (13, 1)]),
  (83, 2, [(2, 1), (41, 1)]),
  (97, 5, [(2, 5), (3, 1)]),
  (101, 2, [(2, 2), (5, 2)]),
  (103, 5, [(2, 1), (3, 1), (17, 1)]),
  (113, 3, [(2, 4), (7, 1)]),
  (127, 3, [(2, 1), (3, 2), (7, 1)]),
  (149, 2, [(2, 2), (37, 1)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (157, 5, [(2, 2), (3, 1), (13, 1)]),
  (223, 3, [(2, 1), (3, 1), (37, 1)]),
  (227, 2, [(2, 1), (113, 1)]),
  (229, 6, [(2, 2), (3, 1), (19, 1)]),
  (239, 7, [(2, 1), (7, 1), (17, 1)]),
  (241, 7, [(2, 4), (3, 1), (5, 1)]),
  (271, 6, [(2, 1), (3, 3), (5, 1)]),
  (277, 5, [(2, 2), (3, 1), (23, 1)]),
  (439, 15, [(2, 1), (3, 1), (73, 1)]),
  (523, 2, [(2, 1), (3, 2), (29, 1)]),
  (541, 2, [(2, 2), (3, 3), (5, 1)]),
  (571, 3, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (607, 3, [(2, 1), (3, 1), (101, 1)]),
  (641, 3, [(2, 7), (5, 1)]),
  (701, 2, [(2, 2), (5, 2), (7, 1)]),
  (809, 3, [(2, 3), (101, 1)]),
  (853, 2, [(2, 2), (3, 1), (71, 1)]),
  (1109, 2, [(2, 2), (277, 1)]),
  (1381, 2, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (1481, 3, [(2, 3), (5, 1), (37, 1)]),
  (1549, 2, [(2, 2), (3, 2), (43, 1)]),
  (1571, 2, [(2, 1), (5, 1), (157, 1)]),
  (1619, 2, [(2, 1), (809, 1)]),
  (1709, 3, [(2, 2), (7, 1), (61, 1)]),
  (1753, 7, [(2, 3), (3, 1), (73, 1)]),
  (1871, 14, [(2, 1), (5, 1), (11, 1), (17, 1)]),
  (2081, 3, [(2, 5), (5, 1), (13, 1)]),
  (2411, 6, [(2, 1), (5, 1), (241, 1)]),
  (2683, 2, [(2, 1), (3, 2), (149, 1)]),
  (2851, 2, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (2969, 3, [(2, 3), (7, 1), (53, 1)]),
  (3313, 10, [(2, 4), (3, 2), (23, 1)]),
  (3881, 13, [(2, 3), (5, 1), (97, 1)]),
  (5003, 2, [(2, 1), (41, 1), (61, 1)]),
  (5939, 2, [(2, 1), (2969, 1)]),
  (6361, 19, [(2, 3), (3, 1), (5, 1), (53, 1)]),
  (7177, 10, [(2, 3), (3, 1), (13, 1), (23, 1)]),
  (8179, 2, [(2, 1), (3, 1), (29, 1), (47, 1)]),
  (9907, 2, [(2, 1), (3, 1), (13, 1), (127, 1)]),
  (14009, 3, [(2, 3), (17, 1), (103, 1)]),
  (19231, 6, [(2, 1), (3, 1), (5, 1), (641, 1)]),
  (20071, 3, [(2, 1), (3, 2), (5, 1), (223, 1)]),
  (38669, 2, [(2, 2), (7, 1), (1381, 1)]),
  (120427, 2, [(2, 1), (3, 1), (20071, 1)]),
  (124193, 3, [(2, 5), (3881, 1)]),
  (137713, 10, [(2, 4), (3, 1), (19, 1), (151, 1)]),
  (252163, 2, [(2, 1), (3, 2), (14009, 1)]),
  (259507, 3, [(2, 1), (3, 2), (13, 1), (1109, 1)]),
  (270163, 2, [(2, 1), (3, 3), (5003, 1)]),
  (572491, 2, [(2, 1), (3, 2), (5, 1), (6361, 1)]),
  (974657, 3, [(2, 6), (97, 1), (157, 1)]),
  (1115399, 17, [(2, 1), (29, 1), (19231, 1)]),
  (12661147, 5, [(2, 1), (3, 2), (71, 1), (9907, 1)]),
  (26915563, 3, [(2, 1), (3, 2), (853, 1), (1753, 1)]),
  (222535301, 2, [(2, 2), (5, 2), (13, 1), (71, 1), (2411, 1)]),
  (304950731, 2, [(2, 1), (5, 1), (7, 1), (607, 1), (7177, 1)]),
  (3924002681, 3, [(2, 3), (5, 1), (13, 1), (59, 1), (79, 1), (1619, 1)]),
  (5194921811, 6, [(2, 1), (5, 1), (13, 1), (41, 1), (974657, 1)]),
  (7694279041, 19, [(2, 7), (3, 1), (5, 1), (7, 1), (572491, 1)]),
  (23399227177, 5, [(2, 3), (3, 1), (13, 1), (17, 2), (259507, 1)]),
  (47358733031, 7, [(2, 1), (5, 1), (7, 1), (2683, 1), (252163, 1)]),
  (55707487657, 7, [(2, 3), (3, 1), (2081, 1), (1115399, 1)]),
  (601681470389, 2, [(2, 2), (239, 1), (271, 1), (701, 1), (3313, 1)]),
  (3713311836749, 2, [(2, 2), (17, 1), (19, 1), (227, 1), (12661147, 1)]),
  (14841476269619, 2, [(2, 1), (229, 1), (541, 1), (1549, 1), (38669, 1)]),
  (38031282940901, 2, [(2, 2), (5, 2), (1709, 1), (222535301, 1)]),
  (304250263527209, 3, [(2, 3), (38031282940901, 1)]),
  (52052423227414873, 5, [(2, 3), (3, 1), (59, 1), (1571, 1), (23399227177, 1)]),
  (235489703970060539, 2, [(2, 1), (1871, 1), (8179, 1), (7694279041, 1)]),
  (1844669347765474229, 2, [(2, 2), (124193, 1), (3713311836749, 1)]),
  (57031027335082578277, 2, [(2, 2), (3, 2), (304950731, 1), (5194921811, 1)]),
  (228124109340330313109, 2, [(2, 2), (57031027335082578277, 1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
def C1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (44223488053546890698609, 3, [(2, 4), (439, 1), (5939, 1), (270163, 1), (3924002681, 1)]),
  (1290172194953476680815969, 3, [(2, 5), (523, 1), (1481, 1), (52052423227414873, 1)]),
  (6139313711781458637405539, 2, [(2, 1), (17, 1), (120427, 1), (26915563, 1), (55707487657, 1)]),
  (196458038777006676396977249, 3, [(2, 5), (6139313711781458637405539, 1)]),
  (3905585810886892726771907729, 6, [(2, 4), (83, 1), (277, 1), (571, 1), (2851, 1), (137713, 1), (47358733031, 1)])]

def C : List (ℕ × ℕ × List (ℕ × ℕ)) := C0 ++ C1

def P : List ℕ := C.map Prod.fst

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem hC0 : C0.all (certOK P) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem hC1 : C1.all (certOK P) = true := by decide +kernel

theorem hC : C.all (certOK P) = true := by
  show (C0 ++ C1).all (certOK P) = true
  simp only [List.all_append, hC0, hC1, Bool.and_self]

theorem hP : ∀ p ∈ P, p.Prime := certs_sound C hC

theorem primeOf (p : ℕ) (h : P.contains p = true) : p.Prime := hP p (List.contains_iff_mem.mp h)

theorem nthEq {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p := by
  rw [← hc]
  exact Nat.nth_count hp

theorem noSmallDiv {m q : ℕ} (hm : m.Prime) (hq : q.Prime) (hs : q ^ 2 ≤ m) : ¬ q ∣ m := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hq hm).mp hd
  subst this
  have := hq.two_le
  nlinarith

def Goal (k : ℕ) : Prop :=
    ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → OMA.S_oeis_a103783.pr k + 2 ≤ q →
        q ^ 2 ≤ primorial (OMA.S_oeis_a103783.pr k) * n - 1 →
        ¬ q ∣ primorial (OMA.S_oeis_a103783.pr k) * n - 1)

theorem wit {k p M n v : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1)
    (hM : primorial p = M) (h1 : 1 ≤ n) (h2 : n < p ^ 2) (hv : M * n - 1 = v) (hvp : v.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ n < OMA.S_oeis_a103783.pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → OMA.S_oeis_a103783.pr k + 2 ≤ q →
        q ^ 2 ≤ primorial (OMA.S_oeis_a103783.pr k) * n - 1 →
        ¬ q ∣ primorial (OMA.S_oeis_a103783.pr k) * n - 1) := by
  unfold OMA.S_oeis_a103783.pr
  rw [nthEq hp hc, hM]
  refine ⟨n, h1, h2, fun q hq _ hs => ?_⟩
  rw [hv] at hs ⊢
  exact noSmallDiv hvp hq hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w11 : Goal 11 := wit (k := 11) (p := 31) (M := 200560490130) (n := 3) (v := 601681470389)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w12 : Goal 12 := wit (k := 12) (p := 37) (M := 7420738134810) (n := 2) (v := 14841476269619)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w13 : Goal 13 := wit (k := 13) (p := 41) (M := 304250263527210) (n := 1) (v := 304250263527209)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w14 : Goal 14 := wit (k := 14) (p := 43) (M := 13082761331670030) (n := 18) (v := 235489703970060539)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w15 : Goal 15 := wit (k := 15) (p := 47) (M := 614889782588491410) (n := 3) (v := 1844669347765474229)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w16 : Goal 16 := wit (k := 16) (p := 53) (M := 32589158477190044730) (n := 7) (v := 228124109340330313109)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w17 : Goal 17 := wit (k := 17) (p := 59) (M := 1922760350154212639070) (n := 23) (v := 44223488053546890698609)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w18 : Goal 18 := wit (k := 18) (p := 61) (M := 117288381359406970983270) (n := 11) (v := 1290172194953476680815969)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w19 : Goal 19 := wit (k := 19) (p := 67) (M := 7858321551080267055879090) (n := 25) (v := 196458038777006676396977249)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w20 : Goal 20 := wit (k := 20) (p := 71) (M := 557940830126698960967415390) (n := 7) (v := 3905585810886892726771907729)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))


end OMA.P_oeis_a103783_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a103783_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a103783_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  have : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20

