import OMAReductions.R_oeis_a103513_R1_H2_R1_H2_R1

-- Step oeis-a103513.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Witnesses for 11 < k ≤ 22 of the conjecture of OEIS A103513 (https://oeis.org/A103513).

namespace OMA.P_oeis_a103513_R1_H2_R1_H2_R1_H1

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
  (41, 6, [(2, 3), (5, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (59, 2, [(2, 1), (29, 1)]),
  (61, 2, [(2, 2), (3, 1), (5, 1)]),
  (67, 2, [(2, 1), (3, 1), (11, 1)]),
  (71, 7, [(2, 1), (5, 1), (7, 1)]),
  (79, 3, [(2, 1), (3, 1), (13, 1)]),
  (83, 2, [(2, 1), (41, 1)]),
  (89, 3, [(2, 3), (11, 1)]),
  (97, 5, [(2, 5), (3, 1)]),
  (101, 2, [(2, 2), (5, 2)]),
  (107, 2, [(2, 1), (53, 1)]),
  (109, 6, [(2, 2), (3, 3)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (179, 2, [(2, 1), (89, 1)]),
  (193, 5, [(2, 6), (3, 1)]),
  (233, 3, [(2, 3), (29, 1)]),
  (251, 6, [(2, 1), (5, 3)]),
  (283, 3, [(2, 1), (3, 1), (47, 1)]),
  (419, 2, [(2, 1), (11, 1), (19, 1)]),
  (467, 2, [(2, 1), (233, 1)]),
  (503, 5, [(2, 1), (251, 1)]),
  (571, 3, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (607, 3, [(2, 1), (3, 1), (101, 1)]),
  (613, 2, [(2, 2), (3, 2), (17, 1)]),
  (643, 11, [(2, 1), (3, 1), (107, 1)]),
  (673, 5, [(2, 5), (3, 1), (7, 1)]),
  (727, 5, [(2, 1), (3, 1), (11, 2)]),
  (761, 6, [(2, 3), (5, 1), (19, 1)]),
  (809, 3, [(2, 3), (101, 1)]),
  (821, 2, [(2, 2), (5, 1), (41, 1)]),
  (839, 11, [(2, 1), (419, 1)]),
  (1069, 6, [(2, 2), (3, 1), (89, 1)]),
  (1103, 5, [(2, 1), (19, 1), (29, 1)]),
  (1399, 13, [(2, 1), (3, 1), (233, 1)]),
  (1423, 3, [(2, 1), (3, 2), (79, 1)]),
  (1451, 2, [(2, 1), (5, 2), (29, 1)]),
  (1553, 3, [(2, 4), (97, 1)]),
  (1609, 7, [(2, 3), (3, 1), (67, 1)]),
  (1619, 2, [(2, 1), (809, 1)]),
  (1667, 2, [(2, 1), (7, 2), (17, 1)]),
  (1847, 5, [(2, 1), (13, 1), (71, 1)]),
  (2017, 5, [(2, 5), (3, 2), (7, 1)]),
  (2617, 5, [(2, 3), (3, 1), (109, 1)]),
  (2903, 5, [(2, 1), (1451, 1)]),
  (3631, 15, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (4363, 2, [(2, 1), (3, 1), (727, 1)]),
  (4567, 3, [(2, 1), (3, 1), (761, 1)]),
  (8069, 2, [(2, 2), (2017, 1)]),
  (9241, 13, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (10069, 2, [(2, 2), (3, 1), (839, 1)]),
  (10093, 2, [(2, 2), (3, 1), (29, 2)]),
  (11083, 2, [(2, 1), (3, 1), (1847, 1)]),
  (12829, 2, [(2, 2), (3, 1), (1069, 1)]),
  (14669, 2, [(2, 2), (19, 1), (193, 1)]),
  (15733, 6, [(2, 2), (3, 2), (19, 1), (23, 1)]),
  (20549, 2, [(2, 2), (11, 1), (467, 1)]),
  (23431, 3, [(2, 1), (3, 1), (5, 1), (11, 1), (71, 1)]),
  (55331, 2, [(2, 1), (5, 1), (11, 1), (503, 1)]),
  (61409, 3, [(2, 5), (19, 1), (101, 1)]),
  (71569, 19, [(2, 4), (3, 2), (7, 1), (71, 1)]),
  (95929, 26, [(2, 3), (3, 1), (7, 1), (571, 1)]),
  (122819, 2, [(2, 1), (61409, 1)]),
  (193757, 2, [(2, 2), (59, 1), (821, 1)]),
  (219143, 5, [(2, 1), (7, 1), (11, 1), (1423, 1)]),
  (222163, 2, [(2, 1), (3, 1), (61, 1), (607, 1)]),
  (245639, 7, [(2, 1), (122819, 1)]),
  (388373, 2, [(2, 2), (151, 1), (643, 1)]),
  (438287, 5, [(2, 1), (219143, 1)]),
  (610429, 2, [(2, 2), (3, 1), (7, 1), (13, 2), (43, 1)]),
  (1332979, 2, [(2, 1), (3, 1), (222163, 1)]),
  (2947669, 2, [(2, 2), (3, 1), (245639, 1)]),
  (23045219, 2, [(2, 1), (7, 1), (23, 1), (71569, 1)]),
  (29803517, 2, [(2, 2), (17, 1), (438287, 1)]),
  (31997113, 5, [(2, 3), (3, 1), (7, 1), (283, 1), (673, 1)]),
  (139931513, 3, [(2, 3), (7, 1), (1553, 1), (1609, 1)]),
  (183681637, 2, [(2, 2), (3, 1), (79, 1), (193757, 1)]),
  (466047601, 7, [(2, 4), (3, 1), (5, 2), (388373, 1)]),
  (26734261153, 5, [(2, 5), (3, 1), (2903, 1), (95929, 1)]),
  (49098516161, 3, [(2, 6), (5, 1), (47, 1), (59, 1), (55331, 1)]),
  (1107300136073, 5, [(2, 3), (13, 1), (41, 1), (11083, 1), (23431, 1)]),
  (1555551835547, 2, [(2, 1), (23, 2), (1103, 1), (1332979, 1)]),
  (3710369067401, 3, [(2, 3), (5, 2), (101, 1), (183681637, 1)]),
  (152125131763603, 2, [(2, 1), (3, 2), (101, 1), (3631, 1), (23045219, 1)]),
  (212002690943291, 2, [(2, 1), (5, 1), (13, 1), (61, 1), (26734261153, 1)]),
  (3074448912942457, 11, [(2, 3), (3, 3), (7, 1), (4363, 1), (466047601, 1)]),
  (6541380632280583, 6, [(2, 1), (3, 2), (11, 1), (83, 1), (109, 1), (151, 1), (2617, 1), (9241, 1)]),
  (193858684604487407, 5, [(2, 1), (7, 1), (19, 1), (1667, 1), (14669, 1), (29803517, 1)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
def C1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (307444891294245701, 2, [(2, 2), (5, 2), (3074448912942457, 1)]),
  (1372929426548752517, 2, [(2, 2), (1619, 1), (212002690943291, 1)]),
  (7395232115977740919, 6, [(2, 1), (3, 2), (13, 1), (83, 1), (10069, 1), (12829, 1), (2947669, 1)]),
  (16294579238595022363, 2, [(2, 1), (3, 6), (10093, 1), (1107300136073, 1)]),
  (20593531883056492081, 11, [(2, 4), (3, 2), (5, 1), (7, 3), (29, 1), (20549, 1), (139931513, 1)]),
  (47130323092075295791, 3, [(2, 1), (3, 1), (5, 1), (31997113, 1), (49098516161, 1)]),
  (64022668226977047817, 5, [(2, 3), (3, 1), (109, 1), (15733, 1), (1555551835547, 1)]),
  (961380175077106319471, 61, [(2, 1), (5, 1), (13, 1), (7395232115977740919, 1)]),
  (4225496102980485155923, 5, [(2, 1), (3, 1), (11, 1), (64022668226977047817, 1)]),
  (58644190679703485491571, 6, [(2, 1), (5, 1), (13, 2), (179, 1), (193858684604487407, 1)]),
  (3929160775540133259504089, 3, [(2, 3), (17, 1), (613, 1), (47130323092075295791, 1)]),
  (125708890738422914045127491, 2, [(2, 1), (5, 1), (610429, 1), (20593531883056492081, 1)]),
  (278970415063340684390685487, 5, [(2, 1), (3, 2), (1399, 1), (8069, 1), (1372929426548752517, 1)]),
  (20364840299624512075310653543, 3, [(2, 1), (3, 4), (125708890738422914045127491, 1)]),
  (1608822383670336453949541228489, 3, [(2, 3), (17, 1), (613, 1), (4567, 1), (4225496102980485155923, 1)])]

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
    (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 1).Prime ∨
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n)

theorem wit {k p H n v : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1)
    (hH : primorial p / 2 = H) (h1 : 1 ≤ n) (h2 : 2 ^ n + 2 ≤ H) (hv : H - 2 ^ n = v) (hvp : v.Prime) :
    (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 1).Prime ∨
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n) := by
  rw [nthEq hp hc, hH]
  refine Or.inr ⟨n, h1, h2, fun q hq _ hs => ?_⟩
  rw [hv] at hs ⊢
  exact noSmallDiv hvp hq hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w12 : Goal 12 := wit (k := 12) (p := 37) (H := 3710369067405) (n := 2) (v := 3710369067401)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w13 : Goal 13 := wit (k := 13) (p := 41) (H := 152125131763605) (n := 1) (v := 152125131763603)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w14 : Goal 14 := wit (k := 14) (p := 43) (H := 6541380665835015) (n := 25) (v := 6541380632280583)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w15 : Goal 15 := wit (k := 15) (p := 47) (H := 307444891294245705) (n := 2) (v := 307444891294245701)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w16 : Goal 16 := wit (k := 16) (p := 53) (H := 16294579238595022365) (n := 1) (v := 16294579238595022363)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w17 : Goal 17 := wit (k := 17) (p := 59) (H := 961380175077106319535) (n := 6) (v := 961380175077106319471)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w18 : Goal 18 := wit (k := 18) (p := 61) (H := 58644190679703485491635) (n := 6) (v := 58644190679703485491571)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w19 : Goal 19 := wit (k := 19) (p := 67) (H := 3929160775540133527939545) (n := 28) (v := 3929160775540133259504089)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w20 : Goal 20 := wit (k := 20) (p := 71) (H := 278970415063349480483707695) (n := 43) (v := 278970415063340684390685487)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w21 : Goal 21 := wit (k := 21) (p := 73) (H := 20364840299624512075310661735) (n := 13) (v := 20364840299624512075310653543)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem w22 : Goal 22 := wit (k := 22) (p := 79) (H := 1608822383670336453949542277065) (n := 20) (v := 1608822383670336453949541228489)
  (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (primeOf _ (by decide +kernel))


end OMA.P_oeis_a103513_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a103513_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a103513_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  have : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22

