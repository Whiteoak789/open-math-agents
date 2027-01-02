import OMAReductions.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a332786.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification for 300 < m <= 600 that no composite m covered by this step passes the Wolstenholme-type test of https://oeis.org/A332786.

namespace A332786Range

open OMA.S_oeis_a332786

def L : List ℕ := [301, 305, 319, 323, 325] ++ [329, 335, 341, 343, 355] ++ [361, 365, 371, 377, 385] ++ [391, 395, 403, 407, 413] ++ [415, 425, 427, 437, 445] ++ [451, 455, 469, 473, 475] ++ [481, 485, 493, 497, 505] ++ [511, 515, 517, 527, 529] ++ [533, 535, 539, 545, 551] ++ [553, 559, 565, 575, 581] ++ [583, 589, 595]

def cand (m : ℕ) : Bool :=
  decide (m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ¬ m.Prime)

set_option maxRecDepth 8192 in
theorem cover : (List.range 300).all (fun i => !cand (301 + i) || decide (301 + i ∈ L)) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk0 : ([301, 305, 319, 323, 325] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk1 : ([329, 335, 341, 343, 355] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk2 : ([361, 365, 371, 377, 385] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk3 : ([391, 395, 403, 407, 413] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk4 : ([415, 425, 427, 437, 445] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk5 : ([451, 455, 469, 473, 475] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk6 : ([481, 485, 493, 497, 505] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk7 : ([511, 515, 517, 527, 529] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk8 : ([533, 535, 539, 545, 551] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk9 : ([553, 559, 565, 575, 581] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem chk10 : ([583, 589, 595] : List ℕ).all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true := by
  decide +kernel

theorem sound (l : List ℕ) (h : l.all (fun m => decide (¬ ((m : ℤ)^2 ∣ a m))) = true) :
    ∀ m ∈ l, ¬ ((m : ℤ)^2 ∣ a m) := fun m hm => of_decide_eq_true (List.all_eq_true.mp h m hm)

theorem allL : ∀ m ∈ L, ¬ ((m : ℤ)^2 ∣ a m) := by
  unfold L
  simp only [List.forall_mem_append]

  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sound _ chk0, sound _ chk1⟩, sound _ chk2⟩, sound _ chk3⟩, sound _ chk4⟩, sound _ chk5⟩, sound _ chk6⟩, sound _ chk7⟩, sound _ chk8⟩, sound _ chk9⟩, sound _ chk10⟩

end A332786Range

open A332786Range in
theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hc h2 h3 _ _
  have h := List.all_eq_true.mp cover (m - 301) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' (by omega : 301 ≤ m)] at h
  have hcand : cand m = true := by
    simp only [cand, decide_eq_true_eq]
    exact ⟨by omega, h3, hc⟩
  simp only [hcand, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact allL m h
