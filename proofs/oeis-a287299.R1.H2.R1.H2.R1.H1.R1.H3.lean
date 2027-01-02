import OMAReductions.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1

-- Credit: @CainMinami

namespace OMA_A287299_H3

private def primes339 : List ℕ := [
  7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167,
  179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419,
  431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643,
  647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907, 911,
  919, 947, 967, 971, 983, 991, 1019, 1031, 1039, 1051, 1063, 1087, 1091, 1103, 1123, 1151, 1163, 1171, 1187, 1223,
  1231, 1259, 1279, 1283, 1291, 1303, 1307, 1319, 1327, 1367, 1399, 1423, 1427, 1439, 1447, 1451, 1459, 1471, 1483, 1487,
  1499, 1511, 1523, 1531, 1543, 1559, 1567, 1571, 1579, 1583, 1607, 1619, 1627, 1663, 1667, 1699, 1723, 1747, 1759, 1783,
  1787, 1811, 1823, 1831, 1847, 1867, 1871, 1879, 1907, 1931, 1951, 1979, 1987, 1999, 2003, 2011, 2027, 2039, 2063, 2083,
  2087, 2099, 2111, 2131, 2143, 2179, 2203, 2207, 2239, 2243, 2251, 2267, 2287, 2311, 2339, 2347, 2351, 2371, 2383, 2399,
  2411, 2423, 2447, 2459, 2467, 2503, 2531, 2539, 2543, 2551, 2579, 2591, 2647, 2659, 2663, 2671, 2683, 2687, 2699, 2707,
  2711, 2719, 2731, 2767, 2791, 2803, 2819, 2843, 2851, 2879, 2887, 2903, 2927, 2939, 2963, 2971, 2999, 3011, 3019, 3023,
  3067, 3079, 3083, 3119, 3163, 3167, 3187, 3191, 3203, 3251, 3259, 3271, 3299, 3307, 3319, 3323, 3331, 3343, 3347, 3359,
  3371, 3391, 3407, 3463, 3467, 3491, 3499, 3511, 3527, 3539, 3547, 3559, 3571, 3583, 3607, 3623, 3631, 3643, 3659, 3671,
  3691, 3719, 3727, 3739, 3767, 3779, 3803, 3823, 3847, 3851, 3863, 3907, 3911, 3919, 3923, 3931, 3943, 3947, 3967, 4003,
  4007, 4019, 4027, 4051, 4079, 4091, 4099, 4111, 4127, 4139, 4159, 4211, 4219, 4231, 4243, 4259, 4271, 4283, 4327, 4339,
  4363, 4391, 4423, 4447, 4451, 4463, 4483, 4507, 4519, 4523, 4547, 4567, 4583, 4591, 4603, 4639, 4643, 4651, 4663, 4679,
  4691, 4703, 4723, 4751, 4759, 4783, 4787, 4799, 4831, 4871, 4903, 4919, 4931, 4943, 4951, 4967, 4987, 4999, 5003
]

private def allQs : List (ℕ × ℕ) := [
  (5, 19), (7, 29), (11, 6), (13, 10), (17, 4), (19, 6), (23, 2), (29, 2), (31, 4), (37, 3),
  (41, 1), (43, 3), (47, 1), (53, 1), (59, 1), (61, 3), (67, 3), (71, 1), (73, 3), (79, 2),
  (83, 1), (89, 1), (97, 3), (101, 1), (103, 2), (107, 1), (109, 3), (113, 1), (127, 2), (131, 1),
  (137, 1), (139, 2), (149, 1), (151, 2), (157, 2), (163, 2), (167, 1), (173, 1), (179, 1), (181, 2),
  (191, 1), (193, 2), (197, 1), (199, 2), (211, 2), (223, 2), (227, 1), (229, 2), (233, 1), (239, 1),
  (241, 2), (251, 1), (257, 1), (263, 1), (269, 1), (271, 2), (277, 2), (281, 1), (283, 2), (293, 1),
  (307, 2), (311, 1), (313, 2), (317, 1), (331, 2), (337, 2), (347, 1), (349, 1), (353, 1), (359, 1),
  (367, 2), (373, 2), (379, 1), (383, 1), (389, 1), (397, 1), (401, 1), (409, 1), (419, 1), (421, 2),
  (431, 1), (433, 2), (439, 1), (443, 1), (449, 1), (457, 1), (461, 1), (463, 2), (467, 1), (479, 1),
  (487, 1), (491, 1), (499, 2), (503, 1), (509, 1), (521, 1), (523, 1), (541, 1), (547, 1), (557, 1),
  (563, 1), (569, 1), (571, 2), (577, 2), (587, 1), (593, 1), (599, 1), (601, 1), (607, 1), (613, 1),
  (617, 1), (619, 2), (631, 1), (641, 1), (643, 1), (647, 1), (653, 1), (659, 1), (661, 2), (673, 2),
  (677, 1), (683, 1), (691, 1), (701, 1), (709, 1), (719, 1), (727, 1), (733, 1), (739, 1), (743, 1),
  (751, 1), (757, 2), (761, 1), (769, 1), (773, 1), (787, 1), (797, 1), (809, 1), (811, 1), (821, 1),
  (823, 2), (827, 1), (829, 1), (839, 1), (853, 1), (857, 1), (859, 2), (863, 1), (877, 1), (881, 1),
  (883, 2), (887, 1), (907, 1), (911, 1), (919, 1), (929, 1), (937, 1), (941, 1), (947, 1), (953, 1),
  (967, 1), (971, 1), (977, 1), (983, 1), (991, 1), (997, 1), (1009, 1)
]

private def primes71 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def primes31 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def smallDivs7 : List ℕ := [2, 3, 5, 7]

private def SFinset : Finset ℕ := primes339.toFinset

private def badUnion (n : ℕ) : Finset ℕ :=
  allQs.foldr (fun qm acc => SFinset.filter (fun p => p ^ 3 % qm.1 ^ 2 = n % qm.1 ^ 2) ∪ acc) ∅

private lemma lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictSorted (b :: rest)

private lemma isStrictSorted_pairwise {L : List ℕ} (h : isStrictSorted L = true) :
    L.Pairwise (· < ·) := by
  match L with
  | [] => exact List.Pairwise.nil
  | [_] => exact List.pairwise_singleton _ _
  | a :: b :: rest =>
    simp only [isStrictSorted, Bool.and_eq_true] at h
    have hab : a < b := lt_of_blt h.1
    have hrest : (b :: rest).Pairwise (· < ·) := isStrictSorted_pairwise h.2
    refine List.Pairwise.cons (fun x hx => ?_) hrest
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp hrest).1 x hx)

private lemma primes339_nodup : primes339.Nodup :=
  (isStrictSorted_pairwise (by decide +kernel : isStrictSorted primes339 = true)).imp
    (fun h => ne_of_lt h)

private lemma SFinset_card : SFinset.card = 339 := by
  rw [SFinset, List.toFinset_card_of_nodup primes339_nodup]
  decide +kernel

private lemma allQs_sum : (allQs.map Prod.snd).sum = 290 := by
  decide +kernel

private lemma mem_primes71_of_prime {d : ℕ} (hd : d.Prime) (hle : d ≤ 71) : d ∈ primes71 := by
  have hchk : (List.range 72).all (fun k =>
      Nat.blt k 2 || primes71.contains k ||
      smallDivs7.any (fun a => Nat.blt a k && Nat.beq (k % a) 0)) = true := by
    decide +kernel
  have hmem : d ∈ List.range 72 := List.mem_range.mpr (by omega)
  have hk := List.all_eq_true.mp hchk d hmem
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at hk
  rcases hk with (h1 | h2) | ⟨a, ha, hlt, hmod⟩
  · have : d < 2 := lt_of_blt h1
    have := hd.two_le; omega
  · exact h2
  · have halt : a < d := lt_of_blt hlt
    have hadvd : a ∣ d := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
    have ha2 : 2 ≤ a := by
      simp only [smallDivs7, List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    rcases hd.eq_one_or_self_of_dvd a hadvd with rfl | rfl <;> omega

private lemma prime_of_no_small_dvd {p : ℕ} (hp2 : 2 ≤ p) (hphi : p < 73 * 73)
    (h : ∀ d ∈ primes71, d < p → p % d ≠ 0) : p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime hp1
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hmf_prime))
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    rcases hmf_dvd with ⟨k, hk⟩
    have hk1 : 1 < k := by
      by_contra hk_le
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp at hk; omega
      · simp at hk; omega
    have hmf_le_k : p.minFac ≤ k := by
      have hk_dvd : k ∣ p := ⟨p.minFac, hk.trans (mul_comm _ _)⟩
      have hkmf_le : k.minFac ≤ k := Nat.minFac_le (by omega)
      have hkmf_dvd : k.minFac ∣ p := (Nat.minFac_dvd k).trans hk_dvd
      have hkmf_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
      exact (Nat.minFac_le_of_dvd hkmf_prime.two_le hkmf_dvd).trans hkmf_le
    calc p.minFac * p.minFac ≤ p.minFac * k := Nat.mul_le_mul_left _ hmf_le_k
      _ = p := hk.symm
  have hmf_le71 : p.minFac ≤ 71 := by
    by_contra hgt
    have h73 : 73 ≤ p.minFac := by
      by_contra h72'
      have heq : p.minFac = 72 := by omega
      rw [heq] at hmf_prime
      exact absurd hmf_prime (by decide)
    have : 73 * 73 ≤ p.minFac * p.minFac := Nat.mul_le_mul h73 h73
    omega
  have hmem := mem_primes71_of_prime hmf_prime hmf_le71
  exact h p.minFac hmem hmf_lt (Nat.mod_eq_zero_of_dvd hmf_dvd)

private lemma primes339_spec {p : ℕ} (hp : p ∈ primes339) :
    p.Prime ∧ p % 4 = 3 ∧ 5 ≤ p ∧ p ≤ 5003 := by
  have hchk : primes339.all (fun x =>
      Nat.ble 5 x && Nat.ble x 5003 && Nat.beq (x % 4) 3 &&
      primes71.all (fun d => Nat.ble x d || !(Nat.beq (x % d) 0))) = true := by
    decide +kernel
  have hx := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨⟨h5, h5003⟩, hmod4⟩, hdivs⟩ := hx
  have hp5 : 5 ≤ p := Nat.le_of_ble_eq_true h5
  have hp5003 : p ≤ 5003 := Nat.le_of_ble_eq_true h5003
  have hp4 : p % 4 = 3 := Nat.eq_of_beq_eq_true hmod4
  refine ⟨prime_of_no_small_dvd (by omega) (by omega) (fun d hd hlt => ?_), hp4, hp5, hp5003⟩
  rcases hdivs d hd with hge | hne
  · have := Nat.le_of_ble_eq_true hge; omega
  · intro heq
    have : Nat.beq (p % d) 0 = true := by simp [heq]
    rw [this] at hne; cases hne

private lemma mem_allQs_of_prime {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hle : q ≤ 1009) :
    ∃ qm ∈ allQs, qm.1 = q := by
  have hchk : (List.range 1010).all (fun k =>
      Nat.blt k 5 || (allQs.map Prod.fst).contains k ||
      primes31.any (fun a => Nat.blt a k && Nat.beq (k % a) 0)) = true := by
    decide +kernel
  have hmem : q ∈ List.range 1010 := List.mem_range.mpr (by omega)
  have hk := List.all_eq_true.mp hchk q hmem
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at hk
  rcases hk with (h1 | h2) | ⟨a, ha, hlt, hmod⟩
  · have : q < 5 := lt_of_blt h1; omega
  · rcases List.mem_map.mp h2 with ⟨qm, hqm, hqeq⟩
    exact ⟨qm, hqm, hqeq⟩
  · have halt : a < q := lt_of_blt hlt
    have hadvd : a ∣ q := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
    have ha2 : 2 ≤ a := by
      simp only [primes31, List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    rcases hq.eq_one_or_self_of_dvd a hadvd with rfl | rfl <;> omega

private def mergeStep (x : ℕ) (xs : List ℕ) (mxs : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => x :: xs
  | y :: ys =>
    if Nat.ble x y then x :: mxs (y :: ys)
    else y :: mergeStep x xs mxs ys

private def mergeNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeStep x xs (mergeNat xs) ys

private def mergePairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat a b :: mergePairs rest

private def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, xss => xss.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | n + 1, xss => mergeAll n (mergePairs xss)

private def fastSort (xs : List ℕ) : List ℕ :=
  mergeAll 10 (xs.map fun x => [x])

private def checkSortedRunAux : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, cur, m => Nat.ble cur m
  | x :: xs, prev, cur, m =>
    if Nat.beq x prev then
      checkSortedRunAux xs prev (cur + 1) m
    else if Nat.ble prev x then
      Nat.ble cur m && checkSortedRunAux xs x 1 m
    else false

private def checkSortedRun (xs : List ℕ) (m : ℕ) : Bool :=
  match xs with
  | [] => true
  | x :: xs => checkSortedRunAux xs x 1 m

private def checkQ (q m : ℕ) : Bool :=
  let q2 := q * q
  let vals := primes339.map (fun p => (p * p * p) % q2)
  checkSortedRun (fastSort vals) m

private lemma mergeStep_perm (x : ℕ) (xs : List ℕ) (mxs : List ℕ → List ℕ)
    (hm : ∀ ys, (mxs ys).Perm (xs ++ ys)) (ys : List ℕ) :
    (mergeStep x xs mxs ys).Perm (x :: (xs ++ ys)) := by
  induction ys with
  | nil => simp [mergeStep]
  | cons y ys ih =>
    unfold mergeStep
    split
    · exact (hm (y :: ys)).cons x
    · exact (ih.cons y).trans
        ((List.Perm.swap x y (xs ++ ys)).trans (List.Perm.cons x List.perm_middle.symm))

private lemma mergeNat_perm (xs ys : List ℕ) : (mergeNat xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeNat]
  | cons x xs ih =>
    simpa [mergeNat] using mergeStep_perm x xs (mergeNat xs) ih ys

private lemma mergePairs_perm (xss : List (List ℕ)) :
    (mergePairs xss).flatten.Perm xss.flatten := by
  match xss with
  | [] => simp [mergePairs]
  | [_] => simp [mergePairs]
  | a :: b :: rest =>
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeNat_perm a b).append (mergePairs_perm rest)

private lemma mergeAll_perm (k : ℕ) (xss : List (List ℕ)) :
    (mergeAll k xss).Perm xss.flatten := by
  induction k generalizing xss with
  | zero => simp [mergeAll]
  | succ k ih =>
    match xss with
    | [] => simp [mergeAll]
    | [_] => simp [mergeAll]
    | a :: b :: rest =>
      exact (ih (mergePairs (a :: b :: rest))).trans (mergePairs_perm (a :: b :: rest))

private lemma flatten_map_singleton (xs : List ℕ) : (xs.map fun x => [x]).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma fastSort_perm (xs : List ℕ) : (fastSort xs).Perm xs := by
  have h := mergeAll_perm 10 (xs.map fun x => [x])
  simpa [fastSort, flatten_map_singleton] using h

private lemma checkSortedRunAux_ge {xs : List ℕ} {prev cur m : ℕ}
    (h : checkSortedRunAux xs prev cur m = true) : ∀ y ∈ xs, prev ≤ y := by
  induction xs generalizing prev cur with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    simp only [checkSortedRunAux] at h
    split_ifs at h with h1 h2
    · have hx : x = prev := Nat.eq_of_beq_eq_true h1
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact ih h y hy
    · have hpx : prev ≤ x := Nat.le_of_ble_eq_true h2
      have hrec : checkSortedRunAux xs x 1 m = true := ((Bool.and_eq_true _ _).mp h).2
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpx
      · exact hpx.trans (ih hrec y hy)

private lemma checkSortedRunAux_count {xs : List ℕ} {prev cur m : ℕ}
    (h : checkSortedRunAux xs prev cur m = true) (r : ℕ) :
    (if r = prev then cur else 0) + xs.count r ≤ m := by
  induction xs generalizing prev cur with
  | nil =>
    simp only [checkSortedRunAux] at h
    have hcm : cur ≤ m := Nat.le_of_ble_eq_true h
    split_ifs <;> simp [hcm]
  | cons x xs ih =>
    simp only [checkSortedRunAux] at h
    split_ifs at h with h1 h2
    · have hx : x = prev := Nat.eq_of_beq_eq_true h1
      have hi := ih h
      subst hx
      rw [List.count_cons]
      by_cases hr : r = x
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte] at hi ⊢; omega
      · have hbeq : (x == r) = false := beq_false_of_ne (Ne.symm hr)
        simp only [hr, hbeq, Bool.false_eq_true, ↓reduceIte] at hi ⊢; omega
    · have hpx : prev ≤ x := Nat.le_of_ble_eq_true h2
      have hne : x ≠ prev := fun heq => by simp [heq] at h1
      have hcm : cur ≤ m := Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp h).1
      have hrec : checkSortedRunAux xs x 1 m = true := ((Bool.and_eq_true _ _).mp h).2
      have hge := checkSortedRunAux_ge hrec
      have hi := ih hrec
      by_cases hrp : r = prev
      · subst hrp
        have hnotmem : r ∉ xs := fun hmem => by
          have := hge r hmem
          omega
        have hc0 : xs.count r = 0 := List.count_eq_zero.mpr hnotmem
        rw [List.count_cons, hc0]
        have hbeq : (x == r) = false := beq_false_of_ne hne
        simp [hbeq, hcm]
      · by_cases hrx : r = x
        · subst hrx
          rw [List.count_cons]
          simp only [beq_self_eq_true, ↓reduceIte, hrp] at hi ⊢
          omega
        · rw [List.count_cons]
          have hbeq : (x == r) = false := beq_false_of_ne (Ne.symm hrx)
          simp only [hrp, hrx, hbeq, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          omega

private lemma checkSortedRun_count {xs : List ℕ} {m : ℕ}
    (h : checkSortedRun xs m = true) (r : ℕ) : xs.count r ≤ m := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have hi := checkSortedRunAux_count h r
    rw [List.count_cons]
    by_cases hr : r = x
    · subst hr; simp only [beq_self_eq_true, ↓reduceIte] at hi ⊢; omega
    · have hbeq : (x == r) = false := beq_false_of_ne (Ne.symm hr)
      simp only [hr, hbeq, Bool.false_eq_true, ↓reduceIte] at hi ⊢; omega

private lemma allQs_check : allQs.all (fun qm => checkQ qm.1 qm.2) = true := by
  decide +kernel

private lemma filter_length_eq_map_count (L : List ℕ) (f : ℕ → ℕ) (r : ℕ) :
    (L.filter (fun p => f p == r)).length = (L.map f).count r := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons]
    by_cases hx : f x = r
    · simp [hx, ih]
    · have h1 : (f x == r) = false := beq_false_of_ne hx
      simp [h1, ih]

private lemma filter_card_le_map_count (L : List ℕ) (f : ℕ → ℕ) (r : ℕ) :
    (L.toFinset.filter (fun p => f p = r)).card ≤ (L.map f).count r := by
  have hsub : L.toFinset.filter (fun p => f p = r) ⊆ (L.filter (fun p => f p == r)).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq] at hp ⊢
    exact hp
  calc (L.toFinset.filter (fun p => f p = r)).card
      ≤ (L.filter (fun p => f p == r)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.filter (fun p => f p == r)).length := List.toFinset_card_le _
    _ = (L.map f).count r := filter_length_eq_map_count L f r

private lemma bad_card_le {q m : ℕ} (hqm : (q, m) ∈ allQs) (r : ℕ) :
    (SFinset.filter (fun p => p ^ 3 % q ^ 2 = r)).card ≤ m := by
  have hchk : checkQ q m = true := List.all_eq_true.mp allQs_check (q, m) hqm
  have hperm := fastSort_perm (primes339.map (fun p => (p * p * p) % (q * q)))
  have hcnt : (primes339.map (fun p => (p * p * p) % (q * q))).count r ≤ m := by
    rw [← hperm.count_eq]
    exact checkSortedRun_count hchk r
  have heq : SFinset.filter (fun p => p ^ 3 % q ^ 2 = r) =
      primes339.toFinset.filter (fun p => (p * p * p) % (q * q) = r) := by
    rw [SFinset]
    congr 1; ext p; simp [pow_succ]
  rw [heq]
  exact (filter_card_le_map_count primes339 (fun p => (p * p * p) % (q * q)) r).trans hcnt

private lemma card_foldr_union_le {α : Type*} [DecidableEq α] {β : Type*}
    (L : List β) (F : β → Finset α) (bound : β → ℕ)
    (hb : ∀ x ∈ L, (F x).card ≤ bound x) :
    (L.foldr (fun x acc => F x ∪ acc) ∅).card ≤ (L.map bound).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have h1 := hb x List.mem_cons_self
    have h2 := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

private lemma mem_foldr_union {α : Type*} [DecidableEq α] {β : Type*}
    (L : List β) (F : β → Finset α) (a : α) :
    a ∈ L.foldr (fun x acc => F x ∪ acc) ∅ ↔ ∃ x ∈ L, a ∈ F x := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private lemma upper_bound_B {n : ℕ} (hlo : 125225135033 ≤ n) (hhi : n < 540745792529) :
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p ^ 3 + 2 < n
    1 + B.card / Nat.log 2 n ≤ 38 := by
  intro B
  have hlog : 36 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hlo)
  have hBsub : B ⊆ ({3} : Finset ℕ) ∪
      (Finset.range 679).image (fun k => 12 * k + 7) ∪
      (Finset.range 679).image (fun k => 12 * k + 11) := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hp_prime, hp4, hpcube⟩ := hp
    have hp_lt : p < 8148 := by
      by_contra hge
      have h1 : 8148 ≤ p := by omega
      have h2 : 8148 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : 540745792529 ≤ 8148 ^ 3 := by norm_num
      omega
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    by_cases h3 : p = 3
    · left; left; exact h3
    · have hndvd3 : ¬ 3 ∣ p := by
        intro hd
        rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2
        · omega
        · exact h3 h2.symm
      have hm3 : p % 3 ≠ 0 := fun hz => hndvd3 (Nat.dvd_of_mod_eq_zero hz)
      have h12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
      rcases h12 with h7 | h11
      · left; right; exact ⟨p / 12, by omega, by omega⟩
      · right; exact ⟨p / 12, by omega, by omega⟩
  have hBcard : B.card ≤ 1359 := by
    calc B.card
        ≤ (({3} : Finset ℕ) ∪ (Finset.range 679).image (fun k => 12 * k + 7) ∪
            (Finset.range 679).image (fun k => 12 * k + 11)).card := Finset.card_le_card hBsub
      _ ≤ (({3} : Finset ℕ) ∪ (Finset.range 679).image (fun k => 12 * k + 7)).card +
            ((Finset.range 679).image (fun k => 12 * k + 11)).card := Finset.card_union_le _ _
      _ ≤ ({3} : Finset ℕ).card + ((Finset.range 679).image (fun k => 12 * k + 7)).card +
            ((Finset.range 679).image (fun k => 12 * k + 11)).card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + (Finset.range 679).card + (Finset.range 679).card := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add (Nat.add_le_add le_rfl Finset.card_image_le) Finset.card_image_le
      _ = 1359 := by simp
  have hdiv1 : B.card / Nat.log 2 n ≤ B.card / 36 :=
    Nat.div_le_div_left hlog (by norm_num)
  have hdiv2 : B.card / 36 ≤ 1359 / 36 :=
    Nat.div_le_div_right hBcard
  omega

private lemma mod_eq_of_dvd_sub {a b d : ℕ} (hab : a ≤ b) (hd : d ∣ b - a) :
    a % d = b % d := by
  rcases hd with ⟨k, hk⟩
  have hb : b = a + d * k := by omega
  rw [hb, Nat.add_mul_mod_self_left]

private lemma mem_SFinset_iff {p : ℕ} : p ∈ SFinset ↔ p ∈ primes339 :=
  List.mem_toFinset

private lemma badUnion_card_le (n : ℕ) : (badUnion n).card ≤ 290 := by
  rw [badUnion]
  calc (allQs.foldr (fun qm acc => SFinset.filter (fun p => p ^ 3 % qm.1 ^ 2 = n % qm.1 ^ 2) ∪ acc) ∅).card
      ≤ (allQs.map Prod.snd).sum :=
        card_foldr_union_le allQs
          (fun qm => SFinset.filter (fun p => p ^ 3 % qm.1 ^ 2 = n % qm.1 ^ 2))
          Prod.snd
          (fun qm hqm => bad_card_le hqm (n % qm.1 ^ 2))
    _ = 290 := allQs_sum

private lemma main_proof : OMA.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  unfold OMA.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1.H3
  intro n hlo hhi hn4 hn36_1 hn36_17
  dsimp only
  let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p ^ 3 + 2 < n
  let C := B.filter fun p =>
    ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q ^ 6 ≤ n) → ¬ q ^ 2 ∣ (n - p ^ 3) / 2
  change 1 + B.card / Nat.log 2 n < C.card
  have hU : 1 + B.card / Nat.log 2 n ≤ 38 := upper_bound_B hlo hhi
  have hSB : SFinset ⊆ B := by
    intro p hp
    have hpm : p ∈ primes339 := mem_SFinset_iff.mp hp
    obtain ⟨hp_prime, hp4, _, hp5003⟩ := primes339_spec hpm
    have hcube : p ^ 3 ≤ 5003 ^ 3 := Nat.pow_le_pow_left hp5003 3
    have h5003c : 5003 ^ 3 + 2 < 125225135033 := by norm_num
    simp only [B, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp_prime, hp4, by omega⟩
  have hsdiff : SFinset \ C ⊆ badUnion n := by
    intro p hp
    rw [badUnion, mem_foldr_union]
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpS, hpnotC⟩ := hp
    have hpB : p ∈ B := hSB hpS
    have hpm : p ∈ primes339 := mem_SFinset_iff.mp hpS
    obtain ⟨hp_prime, hp4, hp5, _⟩ := primes339_spec hpm
    have hcube : p ^ 3 + 2 < n := (Finset.mem_filter.mp hpB).2.2.2
    have hnotgood : ¬ (∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q ^ 6 ≤ n) → ¬ q ^ 2 ∣ (n - p ^ 3) / 2) := by
      intro hgood
      exact hpnotC (Finset.mem_filter.mpr ⟨hpB, hgood⟩)
    push Not at hnotgood
    obtain ⟨q, _, hq_prime, hq_bound, hq_dvd⟩ := hnotgood
    have hq_le1009 : q ≤ 1009 := by
      rcases hq_bound with h1 | h2
      · exact h1
      · by_contra hgt
        have h91 : 91 ≤ q := by omega
        have h91p : 91 ^ 6 ≤ q ^ 6 := Nat.pow_le_pow_left h91 6
        have h91v : 540745792529 ≤ 91 ^ 6 := by norm_num
        omega
    have hp3_mod4 : p ^ 3 % 4 = 3 := by
      have : p ^ 3 % 4 = (p % 4) ^ 3 % 4 := by simp [Nat.pow_mod]
      rw [this, hp4]; norm_num
    have hdiff_mod4 : (n - p ^ 3) % 4 = 2 := by omega
    have htwo_mul : 2 * ((n - p ^ 3) / 2) = n - p ^ 3 := by omega
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      subst hq2
      have h4dvd : 4 ∣ (n - p ^ 3) / 2 := by simpa using hq_dvd
      have h2dvd : 2 ∣ (n - p ^ 3) / 2 := dvd_trans (by norm_num) h4dvd
      omega
    have hqdvd_sub : q ^ 2 ∣ n - p ^ 3 := by
      rw [← htwo_mul]
      exact dvd_mul_of_dvd_right hq_dvd 2
    have hq_ne3 : q ≠ 3 := by
      intro hq3
      subst hq3
      have h9dvd : 9 ∣ n - p ^ 3 := by simpa using hqdvd_sub
      have hmod9 : p ^ 3 % 9 = n % 9 := mod_eq_of_dvd_sub (by omega) h9dvd
      have hndvd3 : ¬ 3 ∣ p := by
        intro hd
        rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
      have hp3_ne0 : p % 3 ≠ 0 := fun hz => hndvd3 (Nat.dvd_of_mod_eq_zero hz)
      have hp_mod9 : p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 4 ∨ p % 9 = 5 ∨ p % 9 = 7 ∨ p % 9 = 8 := by omega
      have hp3_mod9 : p ^ 3 % 9 = 1 ∨ p ^ 3 % 9 = 8 := by
        have hpm9 : p ^ 3 % 9 = (p % 9) ^ 3 % 9 := by simp [Nat.pow_mod]
        rw [hpm9]
        rcases hp_mod9 with h | h | h | h | h | h <;> rw [h] <;> decide
      omega
    have hq5 : 5 ≤ q := by
      have hq2 := hq_prime.two_le
      have hq4 : q ≠ 4 := by
        intro h4; rw [h4] at hq_prime; exact absurd hq_prime (by decide)
      omega
    obtain ⟨qm, hqm_mem, hqm_eq⟩ := mem_allQs_of_prime hq_prime hq5 hq_le1009
    refine ⟨qm, hqm_mem, Finset.mem_filter.mpr ⟨hpS, ?_⟩⟩
    rw [hqm_eq]
    exact mod_eq_of_dvd_sub (by omega) hqdvd_sub
  have hbad_le : (SFinset \ C).card ≤ 290 :=
    (Finset.card_le_card hsdiff).trans (badUnion_card_le n)
  have hScard : SFinset.card = 339 := SFinset_card
  have hC_ge : 49 ≤ C.card := by
    have h1 : SFinset.card ≤ (SFinset \ C).card + C.card := by
      have := Finset.card_sdiff_add_card_inter SFinset C
      have hint : (SFinset ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
      omega
    omega
  omega

end OMA_A287299_H3

theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA_A287299_H3.main_proof
