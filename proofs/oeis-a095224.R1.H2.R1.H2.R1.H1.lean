import OMAReductions.R_oeis_a095224_R1_H2_R1_H2_R1

-- Step oeis-a095224.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of the conjecture of Amarnath Murthy, https://oeis.org/A095224, for 6 < n <= 16.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a233204.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356567)
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.

namespace A095224Range

def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

def small (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 16384) &&
    (List.range 126).all fun i => decide (i+2 < n → ¬ i+2 ∣ n)

lemma small_ok (n : ℕ) (h : small n = true) : n.Prime := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, fun d hd hs => ?_⟩
  have hlt := Nat.sqrt_lt_self h.1.1
  have hmax : Nat.sqrt n < 128 := Nat.sqrt_lt.mpr (by omega)
  simpa only [Nat.sub_add_cancel hd] using h.2 (d - 2) (by omega) (by omega)

inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^80) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 80 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 80 ((n-1)/f.1) % n ≠ 1)

theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 80 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 80 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he




def checkAll : List (ℕ × Cert) → Bool
  | [] => true
  | (p, t) :: rest => checkP 40 p t && checkAll rest

theorem checkAll_ok : ∀ L : List (ℕ × Cert), checkAll L = true → ∀ p ∈ L.map Prod.fst, p.Prime
  | [], _ => by simp
  | (p, t) :: rest, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    intro q hq
    rw [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact check_ok 40 q t h.1
    · exact checkAll_ok rest h.2 q hq

theorem prod_spec : ∀ L : List ℕ, L.Nodup → (∀ p ∈ L, p.Prime) →
    Squarefree L.prod ∧ L.prod.primeFactors.card = L.length ∧ 1 ≤ L.prod
  | [], _, _ => ⟨squarefree_one, by simp, by simp⟩
  | p :: ps, hnd, hall => by
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hall p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hall q (by simp [hq])
    obtain ⟨hsf, hcard, hpos⟩ := prod_spec ps hnd.2 hps
    have hcop : Nat.Coprime p ps.prod := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
      rw [(Nat.prime_dvd_prime_iff_eq hp (hps x hx)).mp hpx] at hnd
      exact hnd.1 hx
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩, ?_, ?_⟩
    · rw [List.prod_cons, hcop.primeFactors_mul, hp.primeFactors]
      have hnotmem : p ∉ ps.prod.primeFactors := fun hm =>
        (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hnotmem, hcard, List.length_cons]
    · rw [List.prod_cons]
      exact Nat.mul_pos hp.pos hpos

theorem answer (n k : ℕ) (L : List (ℕ × Cert))
    (hf : Nat.fib k = (L.map Prod.fst).prod) (hl : (L.map Prod.fst).length = n)
    (hnd : (L.map Prod.fst).Nodup) (hc : checkAll L = true) :
    ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n := by
  obtain ⟨h1, h2, h3⟩ := prod_spec _ hnd (checkAll_ok L hc)
  refine ⟨k, ?_⟩
  rw [hf]
  exact ⟨h3, h1, h2.trans hl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W7 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 7 :=
  answer 7 81 [(2, s), (17, s), (53, s), (109, s), (2269, s), (4373, s), (19441, (c 13 [(2, 4, s), (3, 5, s), (5, 1, s)]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W8 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 8 :=
  answer 8 154 [(13, s), (29, s), (89, s), (199, s), (229769, (c 3 [(2, 3, s), (7, 1, s), (11, 1, s), (373, 1, s)])), (988681, (c 13 [(2, 3, s), (3, 1, s), (5, 1, s), (7, 1, s), (11, 1, s), (107, 1, s)])), (4832521, (c 23 [(2, 3, s), (3, 1, s), (5, 1, s), (7, 1, s), (11, 1, s), (523, 1, s)])), (9321929, (c 13 [(2, 3, s), (7, 1, s), (11, 1, s), (37, 1, s), (409, 1, s)]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W9 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 9 :=
  answer 9 88 [(3, s), (7, s), (43, s), (89, s), (199, s), (263, s), (307, s), (881, s), (967, s)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W10 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 10 :=
  answer 10 165 [(2, s), (5, s), (61, s), (89, s), (661, s), (19801, (c 13 [(2, 3, s), (3, 2, s), (5, 2, s), (11, 1, s)])), (86461, (c 2 [(2, 2, s), (3, 1, s), (5, 1, s), (11, 1, s), (131, 1, s)])), (474541, (c 13 [(2, 2, s), (3, 1, s), (5, 1, s), (11, 1, s), (719, 1, s)])), (518101, (c 10 [(2, 2, s), (3, 1, s), (5, 2, s), (11, 1, s), (157, 1, s)])), (900241, (c 7 [(2, 4, s), (3, 1, s), (5, 1, s), (11, 2, s), (31, 1, s)]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W11 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 11 :=
  answer 11 190 [(5, s), (11, s), (37, s), (113, s), (191, s), (761, s), (9349, s), (29641, (c 7 [(2, 3, s), (3, 1, s), (5, 1, s), (13, 1, s), (19, 1, s)])), (41611, (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (19, 1, s), (73, 1, s)])), (67735001, (c 3 [(2, 3, s), (5, 4, s), (19, 1, s), (23, 1, s), (31, 1, s)])), (87382901, (c 3 [(2, 2, s), (5, 2, s), (11, 1, s), (19, 1, s), (37, 1, s), (113, 1, s)]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W12 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 12 :=
  answer 12 176 [(3, s), (7, s), (43, s), (47, s), (89, s), (199, s), (263, s), (307, s), (881, s), (967, s), (93058241, (c 3 [(2, 6, s), (5, 1, s), (11, 1, s), (26437, 1, (c 5 [(2, 2, s), (3, 1, s), (2203, 1, s)]))])), (562418561, (c 3 [(2, 7, s), (5, 1, s), (11, 1, s), (79889, 1, (c 3 [(2, 4, s), (4993, 1, s)]))]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W13 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 13 :=
  answer 13 260 [(3, s), (5, s), (11, s), (41, s), (131, s), (233, s), (521, s), (2081, s), (3121, s), (24571, (c 7 [(2, 1, s), (3, 3, s), (5, 1, s), (7, 1, s), (13, 1, s)])), (90481, (c 14 [(2, 4, s), (3, 1, s), (5, 1, s), (13, 1, s), (29, 1, s)])), (14736206161, (c 7 [(2, 4, s), (3, 2, s), (5, 1, s), (13, 1, s), (29, 1, s), (233, 2, s)])), (42426476041450801, (c 7 [(2, 4, s), (3, 1, s), (5, 2, s), (13, 1, s), (65101, 1, (c 2 [(2, 2, s), (3, 1, s), (5, 2, s), (7, 1, s), (31, 1, s)])), (41775793, 1, (c 7 [(2, 4, s), (3, 1, s), (870329, 1, (c 3 [(2, 3, s), (108791, 1, (c 7 [(2, 1, s), (5, 1, s), (11, 1, s), (23, 1, s), (43, 1, s)]))]))]))]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W14 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 14 :=
  answer 14 308 [(3, s), (13, s), (29, s), (43, s), (89, s), (199, s), (281, s), (307, s), (229769, (c 3 [(2, 3, s), (7, 1, s), (11, 1, s), (373, 1, s)])), (988681, (c 13 [(2, 3, s), (3, 1, s), (5, 1, s), (7, 1, s), (11, 1, s), (107, 1, s)])), (4832521, (c 23 [(2, 3, s), (3, 1, s), (5, 1, s), (7, 1, s), (11, 1, s), (523, 1, s)])), (9321929, (c 13 [(2, 3, s), (7, 1, s), (11, 1, s), (37, 1, s), (409, 1, s)])), (15252467, (c 2 [(2, 1, s), (7626233, 1, (c 3 [(2, 3, s), (89, 1, s), (10711, 1, s)]))])), (900164950225760603, (c 2 [(2, 1, s), (1151, 1, s), (391036033981651, 1, (c 2 [(2, 1, s), (3, 1, s), (5, 2, s), (151, 1, s), (17264284061, 1, (c 2 [(2, 2, s), (5, 1, s), (29, 1, s), (347, 1, s), (85781, 1, (c 2 [(2, 2, s), (5, 1, s), (4289, 1, s)]))]))]))]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W15 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 15 :=
  answer 15 340 [(3, s), (5, s), (11, s), (41, s), (67, s), (1361, s), (1597, s), (3571, s), (9521, s), (40801, (c 13 [(2, 5, s), (3, 1, s), (5, 2, s), (17, 1, s)])), (63443, (c 2 [(2, 1, s), (31721, 1, (c 11 [(2, 3, s), (5, 1, s), (13, 1, s), (61, 1, s)]))])), (1158551, (c 7 [(2, 1, s), (5, 2, s), (17, 1, s), (29, 1, s), (47, 1, s)])), (12760031, (c 7 [(2, 1, s), (5, 1, s), (17, 1, s), (47, 1, s), (1597, 1, s)])), (3415914041, (c 6 [(2, 3, s), (5, 1, s), (7, 1, s), (11, 1, s), (17, 1, s), (65239, 1, (c 3 [(2, 1, s), (3, 1, s), (83, 1, s), (131, 1, s)]))])), (11614654211954032961, (c 3 [(2, 6, s), (5, 1, s), (7, 1, s), (17, 1, s), (19, 1, s), (53, 1, s), (89, 1, s), (5531, 1, s), (615299, 1, (c 2 [(2, 1, s), (17, 1, s), (18097, 1, (c 5 [(2, 4, s), (3, 1, s), (13, 1, s), (29, 1, s)]))]))]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem W16 : ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = 16 :=
  answer 16 352 [(3, s), (7, s), (43, s), (47, s), (89, s), (199, s), (263, s), (307, s), (881, s), (967, s), (1409, s), (2207, s), (93058241, (c 3 [(2, 6, s), (5, 1, s), (11, 1, s), (26437, 1, (c 5 [(2, 2, s), (3, 1, s), (2203, 1, s)]))])), (562418561, (c 3 [(2, 7, s), (5, 1, s), (11, 1, s), (79889, 1, (c 3 [(2, 4, s), (4993, 1, s)]))])), (6086461133983, (c 6 [(2, 1, s), (3, 1, s), (109423, 1, (c 3 [(2, 1, s), (3, 2, s), (6079, 1, s)])), (9270539, 1, (c 2 [(2, 1, s), (4635269, 1, (c 2 [(2, 2, s), (11, 2, s), (61, 1, s), (157, 1, s)]))]))])), (319702847642258783, (c 5 [(2, 1, s), (13, 1, s), (367, 1, s), (111973, 1, (c 2 [(2, 2, s), (3, 1, s), (7, 1, s), (31, 1, s), (43, 1, s)])), (299222177, 1, (c 5 [(2, 5, s), (11, 1, s), (850063, 1, (c 3 [(2, 1, s), (3, 1, s), (141677, 1, (c 2 [(2, 2, s), (35419, 1, (c 2 [(2, 1, s), (3, 1, s), (5903, 1, s)]))]))]))]))]))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cases (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 16) :
    ∃ k : ℕ, 1 ≤ Nat.fib k ∧ Squarefree (Nat.fib k) ∧ (Nat.fib k).primeFactors.card = n := by
  interval_cases n
  · exact W7
  · exact W8
  · exact W9
  · exact W10
  · exact W11
  · exact W12
  · exact W13
  · exact W14
  · exact W15
  · exact W16

end A095224Range

theorem OMA.solution : OMA.R_oeis_a095224_R1_H2_R1_H2_R1.H1 := fun n h1 h2 => A095224Range.cases n h1 h2
