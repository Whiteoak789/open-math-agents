import OMAReductions.R_oeis_a269304_R3_H1_R1_H1_R1_H2_R1

/-! A forward invariant for Haderlie's map. Related work on the other
residue class, https://github.com/lefttosolve2/open-math-agents/pull/429777,
also found the common value 993 for starts from 305 to 609.

Here we prove that all trajectories pass through 993 when started from 1 to 767.
Instead of testing each trajectory up to a bound on its length, we check
one step at each point of a finite invariant set. Strict increase proves
termination without a bound on how many iterates to check. -/

namespace OMA.HaderlieBasin

open OMA.S_oeis_a269304

private def basin (m : ℕ) : Bool :=
  (1 ≤ m && m ≤ 767) ||
  (768 ≤ m && m ≤ 993 && ! ([768, 784, 832, 851, 864, 868, 875, 876, 882, 884,
    886, 887, 889, 892, 896, 897, 900, 923, 924, 927, 932, 933, 934,
    936, 937, 939, 941, 943, 945, 946, 950, 952, 959, 960, 962, 964,
    966, 967, 968, 969, 972, 975, 980, 984, 986, 987, 988, 989, 990,
    992] : List ℕ).contains m)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem closed : ∀ m : Fin 993, basin m.val →
    m.val < step m.val ∧ step m.val ≤ 993 ∧ basin (step m.val) := by
  decide +kernel

private theorem reaches (m : ℕ) (hm : basin m) (hu : m ≤ 993) :
    ∃ i : ℕ, (step^[i]) m = 993 := by
  rcases hu.eq_or_lt with e | h
  · exact ⟨0, e⟩
  obtain ⟨hs, hb, hc⟩ := closed ⟨m, h⟩ hm
  obtain ⟨i, hi⟩ := reaches (step m) hc hb
  exact ⟨i + 1, hi⟩
termination_by 993 - m
decreasing_by change m < step m at hs; omega

theorem allStarts (m : ℕ) (h : 1 ≤ m) (u : m ≤ 767) :
    ∃ i : ℕ, (step^[i]) m = 993 :=
  reaches m (by simp only [basin, Bool.or_eq_true]; left; simp [h, u]) (by omega)

end OMA.HaderlieBasin

theorem OMA.solution : OMA.R_oeis_a269304_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hl hu _ _ _
  obtain ⟨i, hi⟩ := OMA.HaderlieBasin.allStarts m (by omega) (by omega)
  obtain ⟨j, hj⟩ := OMA.HaderlieBasin.allStarts (m + 1) (by omega) (by omega)
  exact ⟨i, j, hi.trans hj.symm⟩
