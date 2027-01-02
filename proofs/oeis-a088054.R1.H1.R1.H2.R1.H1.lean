import OMAReductions.R_oeis_a088054_R1_H1_R1_H2_R1

-- Credit: @vavo

-- Evaluate 2^e modulo m by processing two binary digits at a time.
private def checkPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, e => 2^e % m
  | f+1, e => (checkPower m f (e/4) ^ 4 * 2^(e%4)) % m

private theorem power_cast (m f e : ℕ) :
    (checkPower m f e : ZMod m) = (2 : ZMod m)^e := by
  induction f generalizing e with
  | zero => simp [checkPower, ZMod.natCast_mod]
  | succ f ih =>
    rw [checkPower, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
    congr 1
    omega

private theorem fermat (q : ℕ) (hp : q.Prime) :
    checkPower q 2800 q % q = 2 % q := by
  let : Fact q.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [power_cast, ZMod.pow_card, Nat.cast_ofNat]

-- Entries 0 and 1 test the upper and lower neighbors respectively.
-- Each larger entry is a proper divisor of one of them.
private def divisorsTable : List ℕ := [
  307, 2441, 311, 313, 887, 317, 593, 2699, 131519, 619,
  1557769, 607, 331, 0, 607, 337, 7937, 1, 661, 11953,
  347, 349, 1229, 353, 38317, 3623, 359, 571, 127529, 4801,
  367, 557, 503, 373, 449, 0, 379, 12113, 383, 0,
  210361, 389, 0, 32749, 316423, 397, 0, 401, 2969, 1471,
  46549, 409, 467, 0, 1319, 418357, 419, 421, 3343, 12203,
  577, 50767, 431, 433, 1811, 0, 439, 54319, 443, 673,
  38603, 449, 727, 31177, 1831, 457, 571, 461, 463, 0,
  467, 169627, 1303, 825413, 3119, 6977, 479, 1217, 0, 16253,
  487, 1613, 491, 3449, 55967, 305423, 499, 2417, 503, 0,
  691, 509, 1753, 186019, 787, 0, 573247, 521, 523, 30139,
  4027, 3769, 7333, 797, 1423, 1699, 159407, 541, 1559, 261593,
  547, 809, 3541, 1850687, 6151, 557, 0, 8423, 563, 298369,
  8807, 569, 571, 887, 0, 577, 0, 797, 7523, 40493,
  587, 17929, 0, 593, 29191, 7043, 599, 601, 471073, 8419,
  607, 2659]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private theorem table : ∀ i : Fin 152,
    let a := (306 + 2*i.val).factorial
    let d := divisorsTable.getD i.val 0
    if d = 0 then checkPower (a+1) 2800 (a+1) % (a+1) ≠ 2 % (a+1)
    else if d = 1 then checkPower (a-1) 2800 (a-1) % (a-1) ≠ 2 % (a-1)
    else 1 < d ∧ d < a-1 ∧ (d ∣ a-1 ∨ d ∣ a+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a088054_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi he _ hm hp
  let i : Fin 152 := ⟨(n-306)/2, by omega⟩
  have hn : 306 + 2*i.val = n := by
    obtain ⟨k, hk⟩ := he
    dsimp [i]
    omega
  have h := table i
  dsimp only at h
  rw [hn] at h
  split at h
  · exact h (fermat _ hp)
  split at h
  · exact h (fermat _ hm)
  · obtain ⟨hlo', hhi', hd | hd⟩ := h
    · have := hm.eq_one_or_self_of_dvd _ hd
      omega
    · have := hp.eq_one_or_self_of_dvd _ hd
      omega
