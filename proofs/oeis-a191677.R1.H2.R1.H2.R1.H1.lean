import OMAReductions.R_oeis_a191677_R1_H2_R1_H2_R1

-- Step oeis-a191677.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a191677.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → ¬ n.Prime → Odd n → ¬ 3 ∣ n → ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

-- Finite verification of the Giuga-Agoh criterion (G. Giuga, 1950;
-- https://en.wikipedia.org/wiki/Agoh%E2%80%93Giuga_conjecture) for odd composite n in (300, 600]
-- prime to 3: each such n has a prime factor p violating (p-1) | (n-1) or p | (n/p - 1).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a191677.R1.H2.R1.H1.lean#L3-L40 (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/358716), adapted to the next range.

namespace OMA.P_oeis_a191677_R1_H2_R1_H2_R1_H1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.2 h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  1 < n → ¬ P n → ¬ 3 ∣ n → P p ∧ p ∣ n ∧ ¬ ((p-1) ∣ (n-1) ∧ p ∣ (n/p-1))

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (301 + 2*(25*j + i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0002000200020007000b0002000200050002000200070002000500110002000b000200020002000200020002003d0002002b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00020002000500020011000200020005000200020002000d0002000200070002000200050002001300020002000500020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000200020005000200020002001300020002000200020007000500020002000200020005000700020002000b0002000d0002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000200070002001100020002000200050002000d000200020005000b0002000700020002000200020002000200050002000b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00020002000500020002000700020005000d0002001700110002000200020002000b00050002000700020002006500020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x00020002000500020002001300020002000b00070002000200050002000200020002000500020002000d0002000200070013, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  exacts [block0, block1, block2, block3, block4, block5]

end OMA.P_oeis_a191677_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a191677_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a191677_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hn ho ht hall
  have hodd := Nat.odd_iff.1 ho
  let a := (n-301)/2
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 301 + 2*(25*(a/25) + (a%25)) = n by omega] at h
  obtain ⟨prime,dvd,bad⟩ := h (by omega) (fun e => hn (ok n e)) ht
  exact bad (hall _ (ok _ prime) dvd)
