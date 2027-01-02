import OMAReductions.R_oeis_a242433_R2
import Mathlib

-- Step oeis-a242433.R2.H2
-- Credit: @Cube-Oakley


-- Landau's theorem (E. Landau, 1908): the number of integers up to n that are sums of two
-- squares is asymptotic to K n / sqrt(log n), with the Landau-Ramanujan constant
-- K = (1/sqrt 2) prod_{p = 3 mod 4} (1 - 1/p^2)^(-1/2).
-- https://en.wikipedia.org/wiki/Landau%E2%80%93Ramanujan_constant
-- https://oeis.org/A064533

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/546ccfc657b61b3c3b6838969554623110e8ceae/proofs/oeis-a047800.R1.H1.lean#L7682-L7732 (via LTS Wiki)
-- Credit: @dito94 (port of facebookresearch/atlas-lean; authors Adam Kiezun, Muse Spark 1.3, @toskua, Avocado)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/546ccfc657b61b3c3b6838969554623110e8ceae/proofs/mo-216198.lean#L6152-L6217 (via LTS Wiki)
-- Credit: @laurilehtinen (Newman Tauberian theorem, Euler product and Karamata Tauberian argument)

/-! The Landau–Ramanujan proof and its analytic dependencies are adapted from
facebookresearch/atlas-lean, revision bb1037a201f548338e370c8c65ad77d82d91d596.
Modified for Lean 4.33.1. Further modified here: unused lemmas removed, and the harmonic
limit and the prime number theorem input replaced so that the constant is explicit.
https://github.com/facebookresearch/atlas-lean/tree/bb1037a201f548338e370c8c65ad77d82d91d596
-/

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


-/

namespace LandauK242433

noncomputable def psiRC {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

section
open Asymptotics Filter Finset Nat Chebyshev ArithmeticFunction
open scoped Topology
open scoped Classical
/-- Indicator of positive integers with no prime factor `≡ 3 mod 4`. -/
noncomputable def lrH (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 then 1 else 0

/-- Indicator of positive integers all of whose prime factors are `≡ 3 mod 4`. -/
noncomputable def lrG (k : ℕ) : ℝ :=
  if k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 then 1 else 0

lemma lrH_zero : lrH 0 = 0 := by simp [lrH]

lemma lrG_zero : lrG 0 = 0 := by simp [lrG]

lemma lrH_one : lrH 1 = 1 := by simp [lrH]

lemma lrG_one : lrG 1 = 1 := by simp [lrG]

lemma lrH_nonneg (n : ℕ) : 0 ≤ lrH n := by
  unfold lrH
  split_ifs <;> norm_num

lemma lrH_le_one (n : ℕ) : lrH n ≤ 1 := by
  unfold lrH
  split_ifs <;> norm_num

lemma lrG_nonneg (k : ℕ) : 0 ≤ lrG k := by
  unfold lrG
  split_ifs <;> norm_num

lemma lrG_le_one (k : ℕ) : lrG k ≤ 1 := by
  unfold lrG
  split_ifs <;> norm_num

lemma lrH_mul (m n : ℕ) : lrH (m * n) = lrH m * lrH n := by
  by_cases hm : m = 0
  · subst hm
    simp [lrH_zero]
  · by_cases hn : n = 0
    · subst hn
      simp [lrH_zero]
    · have hU : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
        Nat.primeFactors_mul hm hn
      have hIff : (m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p % 4 ≠ 3) ↔
          (m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p % 4 ≠ 3) ∧
          (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3) := by
        rw [hU]
        constructor
        · rintro ⟨_, hH⟩
          exact ⟨⟨hm, fun p hp => hH p (Finset.mem_union.mpr (Or.inl hp))⟩,
            ⟨hn, fun p hp => hH p (Finset.mem_union.mpr (Or.inr hp))⟩⟩
        · rintro ⟨⟨hm', hHm⟩, ⟨hn', hHn⟩⟩
          refine ⟨mul_ne_zero hm' hn', fun p hp => ?_⟩
          rcases Finset.mem_union.mp hp with h | h
          · exact hHm p h
          · exact hHn p h
      simp only [lrH, hIff]
      split_ifs with h1 h2 h3 <;> simp_all

lemma lrH_log_eq {n : ℕ} (hn : 1 ≤ n) :
    lrH n * Real.log n
      = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * lrH d * lrH (n / d) := by
  have hn0 : n ≠ 0 := by omega
  have hterm : ∀ d ∈ n.divisors,
      ArithmeticFunction.vonMangoldt d * lrH d * lrH (n / d)
        = ArithmeticFunction.vonMangoldt d * lrH n := by
    intro d hd
    have hdiv : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdeq : d * (n / d) = n := Nat.mul_div_cancel' hdiv
    have hmul : lrH d * lrH (n / d) = lrH n := by
      rw [← lrH_mul, hdeq]
    calc ArithmeticFunction.vonMangoldt d * lrH d * lrH (n / d)
        = ArithmeticFunction.vonMangoldt d * (lrH d * lrH (n / d)) := by ring
      _ = ArithmeticFunction.vonMangoldt d * lrH n := by rw [hmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ArithmeticFunction.vonMangoldt_sum, mul_comm]

lemma lr_sum_swap (F G : ℕ → ℝ) (hF : F 0 = 0) (hG : G 0 = 0)
    (x : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
    = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, G m * ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, F d := by
  classical
  let F' : ArithmeticFunction ℝ := ⟨F, hF⟩
  let G' : ArithmeticFunction ℝ := ⟨G, hG⟩
  have hFG : ∀ n : ℕ, (F' * G') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    calc (F' * G') n = ∑ x ∈ n.divisorsAntidiagonal, F x.1 * G x.2 := by
          rw [ArithmeticFunction.mul_apply]
          apply Finset.sum_congr rfl
          intro x _
          rfl
      _ = ∑ d ∈ n.divisors, F d * G (n / d) :=
          Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)
  have hGF : ∀ n : ℕ, (G' * F') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    have hcomm : G' * F' = F' * G' := mul_comm _ _
    rw [hcomm]
    exact hFG n
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (G' * F') n := by
        apply Finset.sum_congr rfl
        intro n _
        exact (hGF n).symm
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, G' n * ∑ m ∈ Finset.Ioc 0 (⌊x⌋₊ / n), F' m :=
        ArithmeticFunction.sum_Ioc_mul_eq_sum_sum G' F' ⌊x⌋₊
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, G m * ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, F d := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Nat.floor_div_natCast]
        rfl

/-- `H(x)`: count of `n ≤ x` with `lrH n = 1`. -/
noncomputable def lrCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n

/-- `A(x)`: reciprocal sum of `lrH` over `n ≤ x`. -/
noncomputable def lrA (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n / (n : ℝ)

/-- `ψ_h(y)`: von Mangoldt sum restricted by `lrH`. -/
noncomputable def lrPsi (y : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d * lrH d

lemma lr_L_eq (x : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n : ℝ)
    = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m * lrPsi (x / (m : ℝ)) := by
  have hF : (fun d : ℕ => ArithmeticFunction.vonMangoldt d * lrH d) 0 = 0 := by
    simp [lrH_zero]
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n : ℝ)
      = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * lrH d) * lrH (n / d) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [lrH_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      exact lrH_log_eq hn1
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n : ℝ)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d * lrH d) * lrH (n / d) :=
        Finset.sum_congr rfl hterm
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m *
        ∑ d ∈ Finset.Ioc 0 ⌊x / (m : ℝ)⌋₊, ArithmeticFunction.vonMangoldt d * lrH d :=
        lr_sum_swap _ _ hF lrH_zero x
    _ = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m * lrPsi (x / (m : ℝ)) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [lrPsi]

lemma lrCount_nonneg (x : ℝ) : 0 ≤ lrCount x :=
  Finset.sum_nonneg fun n _ => lrH_nonneg n

lemma lrPsi_nonneg (y : ℝ) : 0 ≤ lrPsi y := by
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (lrH_nonneg d)

lemma lrA_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ lrA x := by
  have h1 : 1 ∈ Finset.Ioc 0 ⌊x⌋₊ := by
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (Nat.one_le_floor_iff x).mpr hx⟩
  have h := Finset.single_le_sum
    (fun n _ => div_nonneg (lrH_nonneg n) (Nat.cast_nonneg n)) h1
  simpa [lrH_one, lrA] using h

lemma lrCount_le {y : ℝ} (hy : 0 ≤ y) : lrCount y ≤ y := by
  calc lrCount y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, lrH n := rfl
    _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊y⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => lrH_le_one n
    _ = (⌊y⌋₊ : ℝ) := by simp [Finset.sum_const, Nat.card_Ioc]
    _ ≤ y := Nat.floor_le hy

lemma lrPsi_le_psi (y : ℝ) : lrPsi y ≤ Chebyshev.psi y := by
  simp only [lrPsi, Chebyshev.psi]
  apply Finset.sum_le_sum
  intro d _
  calc ArithmeticFunction.vonMangoldt d * lrH d
      ≤ ArithmeticFunction.vonMangoldt d * 1 :=
        mul_le_mul_of_nonneg_left (lrH_le_one d)
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d := mul_one _

lemma lrPsi_le_mul_self {y : ℝ} (hy : 0 ≤ y) :
    lrPsi y ≤ (Real.log 4 + 4) * y :=
  le_trans (lrPsi_le_psi y) (Chebyshev.psi_le_const_mul_self hy)

/-- `lrH` on a prime is determined by the residue of the prime mod 4. -/
lemma lrH_prime_eq {p : ℕ} (hp : p.Prime) :
    lrH p = if p % 4 = 3 then 0 else 1 := by
  have hmem : ∀ q : ℕ, q ∈ p.primeFactors ↔ q = p := by
    intro q
    constructor
    · intro hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hqdvd := Nat.dvd_of_mem_primeFactors hq
      exact (Nat.prime_dvd_prime_iff_eq hqP hp).mp hqdvd
    · intro hq
      rw [hq]
      exact hp.mem_primeFactors_self
  unfold lrH
  by_cases h : p % 4 = 3
  · rw [if_pos h, if_neg]
    intro hc
    exact hc.2 p ((hmem p).mpr rfl) h
  · rw [if_neg h, if_pos]
    exact ⟨hp.ne_zero, fun q hq => by rw [(hmem q).mp hq]; exact h⟩

/-- The residue-class von Mangoldt function as an `if`. -/
lemma lr_residueClass_eq (d : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d
      = if (d : ZMod 4) = 1 then ArithmeticFunction.vonMangoldt d else 0 := by
  change Set.indicator {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} _ _ = _
  split_ifs with h
  · have hm : d ∈ {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} := h
    exact Set.indicator_of_mem hm _
  · have hm : d ∉ {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} := h
    exact Set.indicator_of_notMem hm _

/-- Pointwise comparison of `Λ · lrH ·` with the residue class of `1 mod 4`. -/
lemma lr_resid_diff_le (d : ℕ) :
    |ArithmeticFunction.vonMangoldt d * lrH d -
      ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d|
      ≤ (if d = 2 then Real.log 2 else 0) +
        (if d.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt d) := by
  by_cases h2 : d = 2
  · subst h2
    have hΛ : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    have hH : lrH 2 = 1 := by
      rw [lrH_prime_eq Nat.prime_two, if_neg (by decide)]
    have hr : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) 2 = 0 := by
      rw [lr_residueClass_eq, if_neg (by decide)]
    rw [hΛ, hH, hr, if_pos rfl, if_pos Nat.prime_two, mul_one, sub_zero,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact le_add_of_nonneg_right le_rfl
  · by_cases hp : d.Prime
    · -- `d` is an odd prime: both sides agree.
      obtain rfl | hodd := hp.eq_two_or_odd'
      · exact absurd rfl h2
      · have hmod : d % 4 = 1 ∨ d % 4 = 3 := by
          have hlt : d % 4 < 4 := Nat.mod_lt d (by norm_num)
          have h2mod : d % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        have hcast : (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) :=
          (ZMod.natCast_mod d 4).symm
        have hΛr : ArithmeticFunction.vonMangoldt d * lrH d
            = ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d := by
          rw [lr_residueClass_eq, lrH_prime_eq hp]
          rcases hmod with h1 | h3
          · have hc : (d : ZMod 4) = 1 := by
              rw [hcast, h1]
              simp
            rw [if_neg (by omega : d % 4 ≠ 3), if_pos hc, mul_one]
          · have hc : (d : ZMod 4) ≠ 1 := by
              rw [hcast, h3]
              decide
            rw [if_pos h3, if_neg hc, mul_zero]
        rw [hΛr, sub_self, abs_zero, if_neg h2, if_pos hp]
        norm_num
    · -- `d` is not prime: both terms lie in `[0, Λ d]`.
      rw [if_neg h2, if_neg hp]
      have ha0 : 0 ≤ ArithmeticFunction.vonMangoldt d * lrH d :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (lrH_nonneg d)
      have ha1 : ArithmeticFunction.vonMangoldt d * lrH d
          ≤ ArithmeticFunction.vonMangoldt d := by
        calc ArithmeticFunction.vonMangoldt d * lrH d
            ≤ ArithmeticFunction.vonMangoldt d * 1 :=
              mul_le_mul_of_nonneg_left (lrH_le_one d)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt d := mul_one _
      have hb0 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d :=
        ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
      have hb1 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d
          ≤ ArithmeticFunction.vonMangoldt d :=
        ArithmeticFunction.vonMangoldt.residueClass_le _ _
      rw [abs_le]
      constructor <;> linarith

/-- For `t ≥ 1`, `log t` is at most four times `t ^ (1/4 : ℝ)`. -/
lemma lr_log_le_four_rpow (t : ℝ) (ht : 1 ≤ t) :
    Real.log t ≤ 4 * t ^ (1/4 : ℝ) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : Real.log (t ^ (1/4 : ℝ)) ≤ t ^ (1/4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos (1/4 : ℝ))
    linarith
  have h2 : Real.log t = 4 * Real.log (t ^ (1/4 : ℝ)) := by
    have hlog := Real.log_rpow htpos (1/4 : ℝ)
    linarith
  linarith

/-- For `t ≥ 1`, `2 * √t * log t` is at most `8 * t ^ (3/4 : ℝ)`. -/
lemma lr_two_sqrt_mul_log_le (t : ℝ) (ht : 1 ≤ t) :
    2 * Real.sqrt t * Real.log t ≤ 8 * t ^ (3/4 : ℝ) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hlog := lr_log_le_four_rpow t ht
  have h2nn : (0 : ℝ) ≤ 2 * t ^ (1/2 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg htpos.le _)
  have hmul := mul_le_mul_of_nonneg_left hlog h2nn
  have e_add : t ^ (1/2 : ℝ) * t ^ (1/4 : ℝ) = t ^ (3/4 : ℝ) := by
    rw [← Real.rpow_add htpos]
    congr 1
    norm_num
  rw [Real.sqrt_eq_rpow]
  calc 2 * t ^ (1/2 : ℝ) * Real.log t
      ≤ 2 * t ^ (1/2 : ℝ) * (4 * t ^ (1/4 : ℝ)) := hmul
    _ = 8 * t ^ (3/4 : ℝ) := by rw [← e_add]; ring

/-- The difference between `lrPsi` and the residue-class psi is at most
`log 2 + (ψ - θ)`. -/
lemma lr_psi_diff_le (y : ℝ) :
    |lrPsi y - psiRC (1 : ZMod 4) y|
      ≤ Real.log 2 + (Chebyshev.psi y - Chebyshev.theta y) := by
  have e : lrPsi y - psiRC (1 : ZMod 4) y
      = ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt d * lrH d -
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d) := by
    unfold lrPsi psiRC
    rw [show Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ by ext k; simp; omega]
    rw [← Finset.sum_sub_distrib]
  have hnp : ∀ z : ℝ, ∑ d ∈ Finset.Ioc 0 ⌊z⌋₊,
        (if d.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt d)
      = Chebyshev.psi z - Chebyshev.theta z := by
    intro z
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : d.Prime
    · rw [if_pos h, if_neg (show ¬¬d.Prime from fun hn => hn h)]
    · rw [if_neg h, if_pos h]
  have h2part : ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, (if d = 2 then Real.log 2 else 0)
      ≤ Real.log 2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs with hmem
    · exact le_refl _
    · exact Real.log_nonneg (by norm_num)
  rw [e]
  calc |∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt d * lrH d -
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d)|
      ≤ ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, |ArithmeticFunction.vonMangoldt d * lrH d -
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, ((if d = 2 then Real.log 2 else 0) +
        (if d.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt d)) :=
        Finset.sum_le_sum fun d _ => lr_resid_diff_le d
    _ = (∑ d ∈ Finset.Ioc 0 ⌊y⌋₊, (if d = 2 then Real.log 2 else 0)) +
        (∑ d ∈ Finset.Ioc 0 ⌊y⌋₊,
          (if d.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt d)) :=
        Finset.sum_add_distrib
    _ ≤ Real.log 2 + (Chebyshev.psi y - Chebyshev.theta y) :=
        add_le_add h2part (le_of_eq (hnp y))

/-- The normalized error between `lrPsi` and the residue-class psi tends to zero. -/
lemma lr_psi_err_tendsto :
    Filter.Tendsto (fun y => (lrPsi y -
      psiRC (1 : ZMod 4) y) / y)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ y in Filter.atTop,
      ‖(lrPsi y - psiRC (1 : ZMod 4) y) / y‖
        ≤ Real.log 2 / y + 8 * y ^ (-1/4 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with y hy
    have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
    have h1 := lr_psi_diff_le y
    have h2 := Chebyshev.psi_sub_theta_le hy
    have h3 := lr_two_sqrt_mul_log_le y hy
    have e1 : y ^ (3/4 : ℝ) / y = y ^ (-1/4 : ℝ) := by
      have h3 : (3/4 : ℝ) - 1 = -1/4 := by norm_num
      rw [← h3, Real.rpow_sub hypos, Real.rpow_one]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hypos.le]
    calc |lrPsi y - psiRC (1 : ZMod 4) y| / y
        ≤ (Real.log 2 + 8 * y ^ (3/4 : ℝ)) / y := by
          apply div_le_div_of_nonneg_right _ hypos.le
          linarith [h1, h2, h3]
      _ = Real.log 2 / y + 8 * y ^ (-1/4 : ℝ) := by
          rw [add_div, mul_div_assoc, e1]
  have hg : Filter.Tendsto (fun y : ℝ => Real.log 2 / y + 8 * y ^ (-1/4 : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => Real.log 2 / y) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (Real.log 2))
    have h2 : Filter.Tendsto (fun y : ℝ => 8 * y ^ (-1/4 : ℝ))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop
        (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 8
      have e : ((-1/4 : ℝ)) = -((1/4 : ℝ)) := by norm_num
      rw [e]
      simpa using h
    simpa using h1.add h2
  exact squeeze_zero_norm' hbound hg

end
section NewmanPNT

open Filter MeasureTheory Finset Complex
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real ComplexOrder


/-! ### Part 3.1: Rectangle Contour Integrals and Cauchy Formula for `F(z) / z` -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, b] × [c, d]`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Elementary real integral `∫ t in u..v, c / (t^2 + c^2) = arctan(v / c) - arctan(u / c)` for `c > 0`. -/
lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ t : ℝ in u..v, c / (t ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.arctan (x / c)) (c / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) t := by
      simpa using (hasDerivAt_id t).div_const c
    have h2 := h1.arctan
    refine h2.congr_deriv ?_
    have hc0 : c ≠ 0 := hc.ne'
    have hpos : (t / c) ^ 2 + 1 ≠ 0 := by positivity
    have hpos2 : t ^ 2 + c ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ => c / (t ^ 2 + c ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable u v)

/-- Odd integral `∫ t in (-R)..R, t / (t^2 + c^2) = 0`. -/
lemma integral_odd_div_sq_add_sq {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ t : ℝ in (-R)..R, t / (t ^ 2 + c ^ 2) = 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
      (t / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * t) t := by
      have hadd := (hasDerivAt_pow 2 t).add (hasDerivAt_const t (c ^ 2))
      refine hadd.congr_deriv ?_; ring
    have h2 := (h1.log (by positivity)).div_const 2
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous (fun t : ℝ => t / (t ^ 2 + c ^ 2)) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable (-R) R)]
  simp

/-- Exact boundary integral of `z⁻¹` around `[a, b] × [-R, R]` containing `0` equals `2πi`. -/
lemma rectIntegral_inv {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  -- Top minus bottom: ∫ x in a..b, (1/(x - iR) - 1/(x + iR)) dx = 2i ∫ x in a..b, R / (x^2 + R^2) dx
  have hcont_bot : Continuous (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hcont_top : Continuous (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_bot.intervalIntegrable a b)
      (hcont_top.intervalIntegrable a b)]
    have hpt : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 * I) * (((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ)) := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      field_simp [h1, h2, h3]
      ring_nf
      rw [show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hR a b]
  -- Right vertical side: I * ∫ y in (-R)..R, 1/(b + i y) dy = 2i * arctan(R / b)
  have hright : I * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) := by
    have hpt : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I)⁻¹ =
        (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : ((y : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + b ^ 2).ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => by positivity))
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const) (fun y => by positivity)))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_div_sq_add_sq hb (-R) R,
      integral_odd_div_sq_add_sq hb R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  -- Left vertical side: -I * ∫ y in (-R)..R, 1/(a + i y) dy = 2i * arctan(R / (-a))
  have hleft : -(I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹)) =
      2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ) := by
    have hna : 0 < -a := neg_pos.mpr ha
    have hpt : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I)⁻¹ =
        -((( (-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by nlinarith : (0 : ℝ) < a ^ 2 + y ^ 2).ne'
      push_cast
      rw [neg_sq, add_comm ((y : ℂ) ^ 2)]
      field_simp [h1, h2]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => -((((-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne'))).neg
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const)
          (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne')))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hna (-R) R, integral_odd_div_sq_add_sq hna R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  have hsum_atan : (Real.arctan (b / R) - Real.arctan (a / R)) + Real.arctan (R / b) + Real.arctan (R / (-a)) = Real.pi := by
    have h1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos hb hR)
      rw [inv_div] at hinv; linarith
    have h2 : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
      rw [inv_div] at hinv; linarith
    have h3 : -Real.arctan (a / R) = Real.arctan ((-a) / R) := by
      rw [neg_div, Real.arctan_neg]
    linarith
  rw [hhoriz, sub_eq_add_neg, add_assoc, hright, hleft]
  have hcomb : 2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) +
      (2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) + 2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ)) =
      2 * I * (((Real.arctan (b / R) - Real.arctan (a / R) + Real.arctan (R / b) + Real.arctan (R / (-a)) : ℝ) : ℂ)) := by push_cast; ring
  rw [hcomb, hsum_atan]
  ring

/-- Cauchy integral formula on a rectangle `[a, b] × [-R, R]` around `0` for `F(z) / z`,
using only `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` + `rectIntegral_inv`. -/
lemma rectIntegral_div_eq_two_pi_I_mul {F : ℂ → ℂ} {U : Set ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : Set.Icc a b ×ℂ Set.Icc (-R) R ⊆ U) :
    rectIntegral (fun z : ℂ => F z / z) a b (-R) R = 2 * (Real.pi : ℂ) * I * F 0 := by
  have h0U : (0 : ℂ) ∈ U := hrect ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp; linarith, by simp [hR.le]⟩⟩
  have hF0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (hU.mem_nhds h0U)
  let φ : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else (F z - F 0) / z
  have hφ_cont : ContinuousOn φ (Set.uIcc a b ×ℂ Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -R ≤ R)]
    intro z hz
    have hzU : z ∈ U := hrect hz
    by_cases hz0 : z = 0
    · subst hz0
      have hlim : Tendsto (fun w : ℂ => (F w - F 0) / (w - 0)) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hF0.hasDerivAt).congr fun w => by
          simp [smul_eq_mul, div_eq_inv_mul]
      have hlim' : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := by
        simp only [φ, ↓reduceIte]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
        simp [hw]
      exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
    · have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hU.mem_nhds hzU)
      have hcont_div : ContinuousAt (fun w : ℂ => (F w - F 0) / w) z :=
        (hFz.continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have hev : φ =ᶠ[𝓝 z] fun w : ℂ => (F w - F 0) / w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [φ, hw]
      exact (hcont_div.congr hev.symm).continuousWithinAt
  have hφ_diff : ∀ x ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-R) R) (max (-R) R) \ {0},
      DifferentiableAt ℂ φ x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.2
    have hx_rect : x ∈ Set.Icc a b ×ℂ Set.Icc (-R) R := by
      have hmin1 : min a b = a := min_eq_left (by linarith)
      have hmax1 : max a b = b := max_eq_right (by linarith)
      have hmin2 : min (-R) R = -R := min_eq_left (by linarith)
      have hmax2 : max (-R) R = R := max_eq_right (by linarith)
      rw [hmin1, hmax1, hmin2, hmax2] at hx
      exact ⟨⟨hx.1.1.1.le, hx.1.1.2.le⟩, ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩
    have hFx : DifferentiableAt ℂ F x := hF.differentiableAt (hU.mem_nhds (hrect hx_rect))
    have hd : DifferentiableAt ℂ (fun w : ℂ => (F w - F 0) / w) x :=
      (hFx.sub (differentiableAt_const _)).div differentiableAt_id hx_ne
    have hev : φ =ᶠ[𝓝 x] fun w : ℂ => (F w - F 0) / w := by
      filter_upwards [isOpen_ne.mem_nhds hx_ne] with w hw
      simp [φ, hw]
    exact hd.congr_of_eventuallyEq hev
  have hrect_zero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    φ ((a : ℂ) + ((-R : ℝ) : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) {0} (Set.countable_singleton 0)
    (by simpa using hφ_cont) (by simpa using hφ_diff)
  have hφ_rect0 : rectIntegral φ a b (-R) R = 0 := by
    simpa [rectIntegral, smul_eq_mul] using hrect_zero
  -- Compare rectIntegral φ with rectIntegral (F / z) - F 0 * rectIntegral (z⁻¹)
  have hcont_F : ContinuousOn F (Set.Icc a b ×ℂ Set.Icc (-R) R) :=
    hF.continuousOn.mono hrect
  have hside_bot : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
      F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_top : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + (R : ℂ) * I) =
      F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
      F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + (R : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_right : ∀ y ∈ Set.uIcc (-R) R, φ ((b : ℂ) + (y : ℂ) * I) =
      F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I) -
      F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_left : ∀ y ∈ Set.uIcc (-R) R, φ ((a : ℂ) + (y : ℂ) * I) =
      F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I) -
      F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hint_side : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc a b) →
      IntervalIntegrable g₁ volume a b := fun g₁ hg => hg.intervalIntegrable
  have hint_vert : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc (-R) R) →
      IntervalIntegrable g₁ volume (-R) R := fun g₁ hg => hg.intervalIntegrable
  have hc_bot_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_bot_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_top_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_top_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_right_F : ContinuousOn (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_right_inv : ContinuousOn (fun y : ℝ => F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hc_left_F : ContinuousOn (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_left_inv : ContinuousOn (fun y : ℝ => F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hsplit : rectIntegral φ a b (-R) R =
      rectIntegral (fun z : ℂ => F z / z) a b (-R) R - F 0 * rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R := by
    unfold rectIntegral
    rw [intervalIntegral.integral_congr hside_bot, intervalIntegral.integral_congr hside_top,
      intervalIntegral.integral_congr hside_right, intervalIntegral.integral_congr hside_left,
      intervalIntegral.integral_sub (hint_side _ hc_bot_F) (hint_side _ hc_bot_inv),
      intervalIntegral.integral_sub (hint_side _ hc_top_F) (hint_side _ hc_top_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_right_F) (hint_vert _ hc_right_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_left_F) (hint_vert _ hc_left_inv),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit, rectIntegral_inv ha hb hR] at hφ_rect0
  linear_combination hφ_rect0

/-! ### Part 3.2: Rectangle-Only Newman Tauberian Theorem -/

/-- Entire truncated Laplace transform `g_T(z) = ∫ t in 0..T, h(t) * exp(-z * t)`. -/
lemma differentiable_truncated_laplace {h : ℝ → ℝ} {M : ℝ}
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hrew : (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun z : ℂ => ∫ t : ℝ, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) ∂μ := by
    ext z; exact intervalIntegral.integral_of_le hT
  rw [hrew]
  let B : ℝ := T * max M 0 * Real.exp ((‖z₀‖ + 1) * T)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z t => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t => -(t : ℂ) * (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      have hbdd : ∀ᵐ t ∂μ, ‖(h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))‖ ≤
          max M 0 * Real.exp (‖z₀‖ * T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
          have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
          rw [h1]
          have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (Complex.abs_re_le_norm z₀)
          calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
            _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        exact mul_le_mul (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (le_max_right _ _)
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) μ :=
        ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd)
    (((Complex.continuous_ofReal.measurable.neg.mul
        (Complex.continuous_ofReal.measurable.comp hh_meas)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [h1]
        have h2 : -z.re ≤ ‖z₀‖ + 1 := le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm z)) hz_norm
        calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      dsimp [B]
      exact mul_le_mul (mul_le_mul ht.2 (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
        (abs_nonneg _) hT) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (h t : ℂ)
      refine h2.congr_deriv ?_; ring)
  exact hres.2.differentiableAt

/-- Key kernel bound on the horizontal sides `y = ±R` of `[-R, R] × [-R, R]`:
`‖1 + (x + y * I)^2 / R^2‖ ≤ 3 * |x| / R` when `|y| = R` and `|x| ≤ R`. -/
lemma norm_newman_kernel_horiz {x y R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (hy : y ^ 2 = R ^ 2) :
    ‖(1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R := by
  have hrew : (1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2) =
      (((x : ℂ) / (R : ℂ)) * (((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hyC : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
    field_simp
    ring_nf
    rw [Complex.I_sq, hyC]
    ring
  rw [hrew, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR.le]
  have hsec : ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖ ≤ 3 := by
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR]
    calc ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
        ≤ ‖(x : ℂ) / (R : ℂ)‖ + ‖2 * ((y : ℂ) / (R : ℂ)) * I‖ := norm_add_le _ _
      _ = |x| / R + 2 * (|y| / R) := by
          rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
          norm_num
      _ ≤ 1 + 2 * 1 := by
          rw [hyabs, div_self hR.ne']
          linarith [div_le_one_of_le₀ hx hR.le]
      _ = 3 := by norm_num
  calc |x| / R * ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
      ≤ |x| / R * 3 := mul_le_mul_of_nonneg_left hsec (by positivity)
    _ = 3 * |x| / R := by ring

/-- Tail Laplace bound on `Re(z) > 0`: `‖(g z - g_T z) * exp(T z)‖ ≤ M / z.re`. -/
lemma norm_laplace_tail_le {h : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp ((T : ℂ) * z)‖ ≤ M / z.re := by
  have hint_Ioi : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul M
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hh_bound t ht.le) (Real.exp_pos _).le
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases hle : t ≤ T; exact Or.inl ⟨ht, hle⟩; exact Or.inr (lt_of_not_ge hle)
    · rintro (h | h); exact h.1; exact lt_of_le_of_lt hT h
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h1.2 h2
  have hsub_eq : g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) =
      ∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [hg z hz, intervalIntegral.integral_of_le hT, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
      add_sub_cancel_left]
  rw [hsub_eq, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hint_T : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi T) volume :=
    hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  have hdom_T : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul M
  have hnorm_le : ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
    calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t in Set.Ioi T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, M * Real.exp (-z.re * t) := by
          refine setIntegral_mono_on hint_T.norm hdom_T measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t (le_trans hT ht.le)) (Real.exp_pos _).le
      _ = M * ∫ t in Set.Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
      _ = M * (-Real.exp (-z.re * T) / (-z.re)) := by
          rw [integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
      _ = M * Real.exp (-z.re * T) / z.re := by ring
  calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
    _ = M / z.re := by rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]

/-- Left half-plane bound for the truncated Laplace transform:
for `z.re < 0`, `‖g_T(z) * exp(T z)‖ ≤ M / (-z.re)`. -/
lemma norm_truncated_laplace_left_le {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖(∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp ((T : ℂ) * z)‖ ≤ M / (-z.re) := by
  have hint : IntervalIntegrable (fun t : ℝ => ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioc 0 T)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤ M * Real.exp (-z.re * T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (t : ℂ)).re = -z.re * t by simp]
      exact mul_le_mul (hh_bound t ht.1.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
        (Real.exp_pos _).le hM
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd).norm)
  rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hnorm_le : ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hdom_cont : Continuous (fun t : ℝ => M * Real.exp (-z.re * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
          refine intervalIntegral.integral_mono_on hT hint (hdom_cont.intervalIntegrable 0 T) fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t ht.1) (Real.exp_pos _).le
      _ = M * ∫ t : ℝ in (0 : ℝ)..T, Real.exp (-z.re * t) := intervalIntegral.integral_const_mul _ _
      _ = M * ((Real.exp (-z.re * T) - Real.exp (-z.re * 0)) / (-z.re)) := by
          congr 1
          have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-z.re * x) / (-z.re))
              (Real.exp (-z.re * t)) t := by
            intro t
            have h1 : HasDerivAt (fun x : ℝ => -z.re * x) (-z.re) t := by
              have := (hasDerivAt_id t).const_mul (-z.re)
              refine this.congr_deriv ?_; ring
            have h2 := h1.exp.div_const (-z.re)
            refine h2.congr_deriv ?_
            have hne : -z.re ≠ 0 := by linarith
            exact mul_div_cancel_right₀ _ hne
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T),
            ← sub_div]
      _ = M * (Real.exp (-z.re * T) - 1) / (-z.re) := by simp [mul_div_assoc]
  calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by
        have hexp1 : Real.exp (-z.re * T) * Real.exp (T * z.re) = 1 := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero]
        calc (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re)
            = M / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re) - Real.exp (T * z.re)) := by ring
          _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by rw [hexp1]
    _ ≤ M / (-z.re) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM (by linarith))
        linarith [Real.exp_pos (T * z.re)]
    _ = M / (-z.re) := mul_one _

/-- Helper: bound the right-half contour integral of `(g - g_T) * kern / z` by `12 * M / R`. -/
lemma newman_right_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc 0 R))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + (R : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc 0 R)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
    ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern Φd
  have hΦd_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φd ((x : ℂ) + (y : ℂ) * I)) (Set.Icc 0 R) →
      ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hx0 : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / x := by
        have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hx0)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_pos hx0]; exact hx.2.le) hy
      rw [abs_of_pos hx0] at h2
      have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [Φd, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / x) * (3 * x / R)) / R := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by field_simp [hx0.ne', hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (0 : ℝ) R] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR_pos.ne]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le hR_pos.le] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp
  have h1_bot := hΦd_horiz (-R) (by ring) hc_bot
  have h2_top := hΦd_horiz R rfl hc_top
  have h3_right : ‖I * ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := (R : ℂ) + (y : ℂ) * I
          have hz_re : z.re = R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_of_pos hR_pos] at this
          have htail : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hR_pos)
            rwa [hz_re] at hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φd, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖
      ≤ ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := by
          linarith [norm_sub_le (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
            (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))]
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- Helper: bound the left-half contour integral of `g_T * kern / z` by `12 * M / R`. -/
lemma newman_leftT_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) 0))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) 0)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let ΦT : ℂ → ℂ := fun z => gT z * kern z / z
    ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern ΦT
  have hΦT_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) →
      ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hnx : 0 < -x := neg_pos.mpr hx.2
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / (-x) := by
        have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; exact hx.2)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_neg hx.2]; linarith [hx.1]) hy
      rw [abs_of_neg hx.2] at h2
      have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [ΦT, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / (-x)) * (3 * (-x) / R)) / R :=
            div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by
            have hx_ne : x ≠ 0 := hx.2.ne
            field_simp [hx_ne, hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (-R) (0 : ℝ)] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith : (-R : ℝ) ≠ 0)]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp
  have h4_bot := hΦT_horiz (-R) (by ring) hc_bot
  have h5_top := hΦT_horiz R rfl hc_top
  have h6_left : ‖I * ∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
          have hz_re : z.re = -R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hR_pos] at this
          have htail : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; linarith)
            rw [hz_re, neg_neg] at hraw
            exact hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [ΦT, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
      ≤ ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
          have := norm_add_le (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
            (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))
          rw [norm_neg] at this; linarith
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- **Newman's Tauberian Theorem** proved via rectangle contours only:
if `h : ℝ → ℝ` is measurable and bounded on `[0, ∞)` and its Laplace transform extends
holomorphically to an open neighborhood `U` of `{z | 0 ≤ z.re}`, then `∫_0^T h(t) dt → g(0)`. -/
theorem newman_tauberian_rect {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_holo : DifferentiableOn ℂ g U)
    (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick R ≥ 1 large enough that 24 * M / (2 * π * R) < ε / 2
  let R : ℝ := max 1 (24 * M / (Real.pi * ε) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_big : 24 * M / R < Real.pi * ε := by
    have hgt : 24 * M / (Real.pi * ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hgt
    rw [div_lt_iff₀ hR_pos]; linarith
  -- By compactness of {0} × [-R, R] ⊆ U, pick δ ∈ (0, 1] such that [-δ, R] × [-R, R] ⊆ U
  let Kvert : Set ℂ := ({0} : Set ℝ) ×ℂ Set.Icc (-R) R
  have hKvert_compact : IsCompact Kvert := isCompact_singleton.reProdIm isCompact_Icc
  have hKvert_sub : Kvert ⊆ U := fun z hz => hU_sub (by simp [Kvert] at hz; exact hz.1.ge)
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hKvert_compact.exists_thickening_subset_open hU hKvert_sub
  let δ : ℝ := min 1 (min R (δ₀ / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_R : δ ≤ R := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(0 : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩)
      · exact ⟨by simp, by simpa using hz.2⟩
      · have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
          rw [dist_eq_norm]
          have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_neg hre]
        linarith [hz.1.1]
  -- Continuous bound B_g on ‖g z‖ over the compact left box [-δ, 0] × [-R, R]
  let BoxL : Set ℂ := Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R
  have hBoxL_sub : BoxL ⊆ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hR_pos.le⟩, hz.2⟩
  have hBoxL_compact : IsCompact BoxL := isCompact_Icc.reProdIm isCompact_Icc
  have hg_cont_box : ContinuousOn (fun z : ℂ => ‖g z‖) BoxL :=
    (hg_holo.continuousOn.mono (Set.Subset.trans hBoxL_sub hrect_sub)).norm
  obtain ⟨Bg, hBg⟩ := hBoxL_compact.exists_bound_of_continuousOn hg_cont_box
  let B : ℝ := max Bg 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hBg' : ∀ z ∈ BoxL, ‖g z‖ ≤ B := fun z hz => by
    have := hBg z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  -- Compute constant C_L for the left g-integrals so total left g-error ≤ C_L * (exp(-T δ) + 1 / T)
  let Kleft : ℝ := B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * (2 * R)
  let Khoriz : ℝ := 2 * (3 * B / R)
  have hKleft_nn : 0 ≤ Kleft := by positivity
  have hKhoriz_nn : 0 ≤ Khoriz := by positivity
  -- Choose T₀ ≥ 1 large enough that Kleft * exp(-T δ) + Khoriz / T < π * ε
  have hlim_left : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ) + Khoriz / T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ => Real.exp (-T * δ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.atTop_mul_const hδ_pos tendsto_id)).congr
            fun T => by simp [neg_mul])
      simpa using hexp.const_mul Kleft
    have h2 : Tendsto (fun T : ℝ => Khoriz / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_left) (Real.pi * ε) (by positivity)
  refine ⟨max 1 T₁, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by linarith
  have hleft_small : Kleft * Real.exp (-T * δ) + Khoriz / T < Real.pi * ε := by
    have h := hT₁ T (le_trans (le_max_right _ _) hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Define g_T and the two holomorphic products F_g, F_T
  let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_truncated_laplace hh_meas hh_bound hT_pos.le
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) := by
    dsimp [gT]; simp
  let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
  have hkern_diff : Differentiable ℂ kern :=
    (differentiable_const _ |>.mul differentiable_id |>.cexp).mul
      ((differentiable_const _).add ((differentiable_id.pow 2).div_const _))
  have hkern0 : kern 0 = 1 := by simp [kern]
  let Fg : ℂ → ℂ := fun z => g z * kern z
  let FT : ℂ → ℂ := fun z => gT z * kern z
  have hFg_diff : DifferentiableOn ℂ Fg U := hg_holo.mul hkern_diff.differentiableOn
  have hFT_diff : DifferentiableOn ℂ FT Set.univ := (hgT_diff.mul hkern_diff).differentiableOn
  -- Apply Cauchy rectangle formula to Fg on [-δ, R] × [-R, R] and FT on [-R, R] × [-R, R]
  have hC_g := rectIntegral_div_eq_two_pi_I_mul (F := Fg) (U := U) (a := -δ) (b := R) (R := R)
    (by linarith) hR_pos hR_pos hU hFg_diff hrect_sub
  have hC_T := rectIntegral_div_eq_two_pi_I_mul (F := FT) (U := Set.univ) (a := -R) (b := R) (R := R)
    (by linarith) hR_pos hR_pos isOpen_univ hFT_diff (Set.subset_univ _)
  have hFg0 : Fg 0 = g 0 := by simp [Fg, hkern0]
  have hFT0 : FT 0 = gT 0 := by simp [FT, hkern0]
  rw [hFg0] at hC_g
  rw [hFT0] at hC_T
  -- Subtract the two rectangle formulas and split horizontal integrals at x = 0!
  let Φg : ℂ → ℂ := fun z => Fg z / z
  let ΦT : ℂ → ℂ := fun z => FT z / z
  let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
  have hΦd_eq : ∀ z : ℂ, Φg z - ΦT z = Φd z := fun z => by dsimp [Φg, ΦT, Φd, Fg, FT]; ring
  have hcont_Φg_bot : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_top : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_bot : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_top : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_right : ContinuousOn (fun y : ℝ => Φg ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp; linarith, by simp⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_right : ContinuousOn (fun y : ℝ => ΦT ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_Φg_left : ContinuousOn (fun y : ℝ => Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_left : ContinuousOn (fun y : ℝ => ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  -- Split horizontal integrals at x = 0 and combine right halves!
  have h2pi_eq : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
      (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
       (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))) +
      ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
       I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) := by
    have hsub_C : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectIntegral Φg (-δ) R (-R) R - rectIntegral ΦT (-R) R (-R) R := by
      rw [mul_sub, hC_g, hC_T]
    rw [hsub_C]
    unfold rectIntegral
    have hsplit_g_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_g_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hcomb_bot : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_top : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + (R : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + (R : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_right : (∫ y : ℝ in (-R)..R, Φg ((R : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ΦT ((R : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_right.intervalIntegrable_of_Icc (by linarith))
        (hcont_ΦT_right.intervalIntegrable_of_Icc (by linarith))]
      exact intervalIntegral.integral_congr fun y _ => hΦd_eq _
    rw [hsplit_g_bot, hsplit_g_top, hsplit_T_bot, hsplit_T_top, ← hcomb_bot, ← hcomb_top, ← hcomb_right]
    ring
  -- Now bound the 3 groups using our helpers!
  have hA : ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_right_piece_bound hM hR_pos hT_pos hh_meas hh_bound hg_lap
      (by
        have h1 := hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
      (by
        have h1 := hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
  have hB_est : ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_leftT_piece_bound hM hR_pos hT_pos hh_meas hh_bound
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Pieces 7 & 8: Left horizontal sides (-δ..0 at y = ±R) for Φg: each ≤ (3 * B / R) / T
  have hΦg_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) →
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖ ≤ (3 * B / R) / T := by
    intro y hy hc
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR_pos]
    have hdom_cont : Continuous (fun x : ℝ => (3 * B / R) * Real.exp (T * x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), ‖Φg ((x : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), (3 * B / R) * Real.exp (T * x) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hc.norm.intervalIntegrable_of_Icc (by linarith))
            (hdom_cont.intervalIntegrable (-δ) 0) fun x hx => ?_
          set z : ℂ := (x : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simpa [z] using hx, by
            have hz_im : z.im = y := by simp [z]
            exact Set.mem_Icc.mpr (by rw [hz_im]; exact abs_le.mp hyabs.le)⟩
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_im_le_norm z
            simpa [z, hyabs] using this
          have hx_abs : |x| ≤ R := by rw [abs_of_nonpos hx.2]; linarith [hx.1, hδ_le_R]
          have hkern : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
            norm_newman_kernel_horiz hR_pos hx_abs hy
          have hkern3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 :=
            le_trans hkern (by
              have : |x| / R ≤ 1 := div_le_one_of_le₀ hx_abs hR_pos.le
              linarith [show 3 * |x| / R = 3 * (|x| / R) by ring])
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * x by simp [z]]
          calc ‖g z‖ * Real.exp (T * x) * ‖(1        : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (T * x) * 3) / R :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hkern3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = (3 * B / R) * Real.exp (T * x) := by ring
      _ = (3 * B / R) * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) :=
          intervalIntegral.integral_const_mul _ _
      _ = (3 * B / R) * ((1 - Real.exp (T * (-δ))) / T) := by
          congr 1
          have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
            intro x
            have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
              have := (hasDerivAt_id x).const_mul T
              refine this.congr_deriv ?_; ring
            refine (h1.exp.div_const T).congr_deriv ?_
            exact mul_div_cancel_right₀ _ hT_pos.ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-δ) 0),
            ← sub_div, mul_zero, Real.exp_zero]
      _ ≤ (3 * B / R) * (1 / T) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hT_pos.le) (by positivity)
          linarith [Real.exp_pos (T * (-δ))]
      _ = (3 * B / R) / T := by ring
  have h7_bot : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz (-R) (by ring) (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
  have h8_top : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz R rfl (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Piece 9: Left vertical side (x = -δ, y ∈ [-R, R]) for Φg: ≤ Kleft * exp(-T * δ)
  have h9_left : ‖I * ∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      Kleft * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ)) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simp [z, hδ_pos.le], ⟨by simpa [z] using hy.1.le, by simpa [z] using hy.2⟩⟩
          have hz_re : z.re = -δ := by simp [z]
          have hz_norm : δ ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hδ_pos] at this
          have hk_le : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by
            have hzsq : ‖z‖ ^ 2 ≤ δ ^ 2 + R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = -T * δ by simp [z]]
          calc ‖g z‖ * Real.exp (-T * δ) * ‖(1        : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (-T * δ) * (1 + (δ ^ 2 + R ^ 2) / R ^ 2)) / δ :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hk_le (norm_nonneg _) (by positivity)) hδ_pos hz_norm
            _ = B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ) := by ring
      _ = Kleft * Real.exp (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          dsimp [Kleft]; ring
  -- Combine all 3 groups!
  have htot : 2 * Real.pi * ‖g 0 - gT 0‖ < 2 * Real.pi * ε := by
    have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [← hnorm_lhs, h2pi_eq]
    have hC_est : ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        Kleft * Real.exp (-T * δ) + Khoriz / T := by
      calc _ ≤ ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              linarith [norm_sub_le (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
                (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))]
        _ ≤ (3 * B / R) / T + (3 * B / R) / T + Kleft * Real.exp (-T * δ) := by linarith
        _ = Kleft * Real.exp (-T * δ) + Khoriz / T := by dsimp [Khoriz]; ring
    calc _ ≤ 12 * M / R + 12 * M / R + (Kleft * Real.exp (-T * δ) + Khoriz / T) := by
          have h1 := norm_add_le
            (((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
             (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
              (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))))
            ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
             I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
          have h2 := norm_add_le
            ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)))
            (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
             (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
          linarith
      _ < Real.pi * ε + Real.pi * ε := by
          have h24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
          linarith
      _ = 2 * Real.pi * ε := by ring
  rw [dist_eq_norm, ← hgT0, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-! ### Part 3.3: Prime Number Theorem in Residue Class `1 mod 4` and `ψ_a(x) / x → 1/2` -/

/-- Chebyshev `ψ(x; 4, 1) = ∑_{n ≤ x, n ≡ 3 mod 4} Λ(n)`. -/
noncomputable def psi3 (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n

lemma psi3_nonneg (x : ℝ) : 0 ≤ psi3 x :=
  sum_nonneg fun n _ => by
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

lemma psi3_mono : Monotone psi3 := fun x y hxy => by
  unfold psi3
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy)) fun n _ _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma psi3_le_psi (x : ℝ) : psi3 x ≤ ψ x := by
  unfold psi3
  rw [Chebyshev.psi_eq_sum_Icc]
  have h0 : ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    have : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [h0]
  refine sum_le_sum fun n _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- `ψ(x; 4, 1) / x → 1/2` as `x → ∞`, proved via Newman's Tauberian theorem and Mathlib's
`LFunctionResidueClassAux (1 : ZMod 4)`. -/
theorem tendsto_psi3_div_self : Tendsto (fun x : ℝ => psi3 x / x) atTop (𝓝 (1 / 2)) := by
  have ha_unit : IsUnit (1 : ZMod 4) := by decide
  have htot4 : (4 : ℕ).totient = 2 := by decide
  let h : ℝ → ℝ := fun u => psi3 (Real.exp u) / Real.exp u - 1 / 2
  have hh_meas : Measurable h := by
    have h1 : Measurable (fun u : ℝ => psi3 (Real.exp u)) :=
      (psi3_mono.comp Real.exp_monotone).measurable
    exact (h1.div Real.continuous_exp.measurable).sub measurable_const
  let M : ℝ := Real.log 4 + 5
  have hM_nn : 0 ≤ M := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hh_bound : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M := by
    intro u _
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) hexp_pos.le
    have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
      rw [div_le_iff₀ hexp_pos]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self hexp_pos.le)
    dsimp [h, M]
    rw [abs_le]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  let g : ℂ → ℂ := fun z =>
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) (z + 1) - 1 / 2) / (z + 1)
  let U : Set ℂ :=
    {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0 ∧
      ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0} :=
      isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).continuous.comp
        (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
          DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 4)),
            {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      refine isOpen_biInter_finset fun χ _ => ?_
      by_cases hχ : χ = 1
      · simp [hχ]
      · have hset : {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
            {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
          ext z; simp [hχ]
        rw [hset]
        exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          (continuous_id.add continuous_const))
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hz1 : 1 ≤ (z + 1).re := by simp; exact hz_re
    refine ⟨?_, ?_, fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz1⟩
    · intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    · by_cases hs : z + 1 = 1
      · rw [hs]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 4
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
        exact mul_ne_zero (sub_ne_zero.mpr hs)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 4) (.inr hs) hz1)
  have hg_holo : DifferentiableOn ℂ g U := by
    intro z hz
    have hshift : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have haux : DifferentiableAt ℂ
        (fun w : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) (w + 1)) z := by
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.sub ?_ ?_
      · have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ 4) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ 4 (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunctionTrivChar₁ 4 (z + 1)) hshift
        exact hd1.neg.div hd0 hz.2.1
      · refine DifferentiableAt.fun_sum fun χ hχ => ?_
        have hne : χ ≠ 1 := by simpa using hχ
        have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunction hne).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunction χ (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunction hne (z + 1)) hshift
        exact (hd1.const_mul _).div hd0 (hz.2.2 χ hne)
    exact ((haux.sub (differentiableAt_const _)).div hshift hz.1).differentiableWithinAt
  -- Verify Laplace transform identity g(z) = ∫_0^∞ h(u) * exp(-z * u) du for 0 < z.re
  have hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs : 1 < s.re := by simp [s]; exact hz
    have hs0 : s ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have haux_eq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha_unit hs
    simp only [htot4, Nat.cast_ofNat, s, add_sub_cancel_right] at haux_eq
    have hf_nonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n := fun n => by
      simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hf_O : (fun n : ℕ => ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k)
        =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨Real.log 4 + 4, eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
      have hnn : 0 ≤ ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k :=
        sum_nonneg fun k _ => hf_nonneg k
      rw [Real.norm_of_nonneg hnn, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have hle : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k ≤ psi3 n := by
        unfold psi3; rw [Nat.floor_natCast]
      exact le_trans hle (le_trans (psi3_le_psi n) (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)))
    have hL_int := LSeries_eq_mul_integral_of_nonneg
      (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4)) zero_le_one hs hf_O hf_nonneg
    -- Change variables t = exp u on (1, ∞) ↔ u ∈ (0, ∞):
    have hsubst : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        ∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
      have hcomp := MeasureTheory.integral_comp_exp_Ioi (a := (0 : ℝ))
        (g := fun t : ℝ => (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      rw [Real.exp_zero] at hcomp
      have hLHS_eq : ∫ t in Set.Ioi (1 : ℝ),
            (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k : ℂ)) *
              (t : ℂ) ^ (-(s + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        unfold psi3; push_cast; rfl
      rw [hLHS_eq, ← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
      rw [Complex.real_smul, hcpow, Complex.ofReal_div, Complex.ofReal_exp]
      have hexp_ne : Complex.exp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hexp_comb : Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)) =
          (Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; dsimp [s]; ring
      calc Complex.exp (u : ℂ) * ((psi3 (Real.exp u) : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)))
          = (psi3 (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))) := by ring
        _ = (psi3 (Real.exp u)        : ℂ) * ((Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ))) := by
            rw [hexp_comb]
        _ = (psi3 (Real.exp u) : ℂ) / Complex.exp (u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
            rw [div_eq_mul_inv]; ring
    -- Subtract ∫_0^∞ (1/2) * exp(-z * u) du = (1/2) / z
    have hexp_int : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) = z⁻¹ := by
      have h1 := integral_exp_mul_complex_Ioi (a := -z) (by simp; exact hz) 0
      simpa [div_eq_mul_inv] using h1
    have hint1 : IntegrableOn (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      have hmeas : AEStronglyMeasurable (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) (volume.restrict (Set.Ioi 0)) :=
        ((Complex.continuous_ofReal.measurable.comp
            ((psi3_mono.comp Real.exp_monotone).measurable.div Real.continuous_exp.measurable)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (psi3_nonneg _) (Real.exp_pos u).le), Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (Real.exp_pos u)]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
    have hint2 : IntegrableOn (fun u : ℝ => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)))
        (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      refine Integrable.mono' hdom
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_exp,
        show (-z * (u : ℂ)).re = -z.re * u by simp]
    have hRHS_eq : ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
        (∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) - ((1 / 2 : ℂ) * z⁻¹) := by
      have hpt : ∀ u : ℝ, (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
          ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) -
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
        intro u; dsimp [h]; push_cast; ring
      simp_rw [hpt]
      rw [integral_sub hint1 hint2, integral_const_mul, hexp_int]
      push_cast; rfl
    rw [hRHS_eq, ← hsubst]
    have hI_eq : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n : ℂ)) s / s := by
      rw [hL_int, mul_div_cancel_left₀ _ hs0]
    rw [hI_eq]
    dsimp [g]
    rw [haux_eq]
    have hz1 : (z + 1 : ℂ) ≠ 0 := hs0
    have h1z : (1 + z : ℂ) ≠ 0 := by rw [add_comm]; exact hz1
    dsimp [s]
    field_simp [hz1, h1z, hz0]
    ring
  -- Apply Newman's Tauberian theorem to get ∫_0^T h(u) du → g(0)!
  have hnewman := newman_tauberian_rect hM_nn hh_meas hh_bound hU_open hU_sub hg_holo hg_lap
  have hreal_lim : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T, h u) atTop (𝓝 (g 0).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hnewman
    refine h1.congr fun T => ?_
    simp [intervalIntegral.integral_ofReal]
  -- Deduce ψ₃(x) / x → 1/2 from convergence of ∫_0^T (ψ₃(e^u)/e^u - 1/2) du and monotonicity of ψ₃!
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  have hlog_hi : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog_lo : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  -- Differences ∫_T^(T + c) h(u) du → 0 as T → ∞ for c = log(1+δ) and c = -log(1-δ)
  have hdiff_zero : ∀ c : ℝ, Tendsto (fun T : ℝ => ∫ u : ℝ in T..(T + c), h u) atTop (𝓝 0) := by
    intro c
    have hshift : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..(T + c), h u) atTop (𝓝 (g 0).re) :=
      hreal_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub := hshift.sub hreal_lim
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max 0 (-c))] with T hT
    have hT0 : 0 ≤ T := le_trans (le_max_left _ _) hT
    have hTc0 : 0 ≤ T + c := by linarith [le_trans (le_max_right _ _) hT]
    have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable h volume a b := by
      intro a b ha hb
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu0 : 0 ≤ u := by
        rcases le_total a b with hab | hab
        · rw [Set.uIoc_of_le hab] at hu; exact le_trans ha hu.1.le
        · rw [Set.uIoc_of_ge hab] at hu; exact le_trans hb hu.1.le
      simpa [Real.norm_eq_abs] using hh_bound u hu0
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT0)
      (hint T (T + c) hT0 hTc0)
    linarith
  have hev_hi := (hdiff_zero (Real.log (1 + δ))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < Real.log (1 + δ) * (ε / 4)))
  have hev_lo := ((hdiff_zero (-Real.log (1 - δ))).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.log (1 - δ))))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < (-Real.log (1 - δ)) * (ε / 4)))
  have hev_all : ∀ᶠ x : ℝ in atTop, dist (psi3 x / x) (1 / 2) < ε := by
    filter_upwards [Real.tendsto_log_atTop.eventually hev_hi,
      Real.tendsto_log_atTop.eventually hev_lo, eventually_ge_atTop (2 : ℝ)] with x hxhi hxlo hx2
    have hx_pos : 0 < x := by linarith
    have hhint : ∀ a b : ℝ, a ≤ b → IntervalIntegrable h volume a b := fun a b hab => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) (Real.exp_pos u).le
      have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
        rw [div_le_iff₀ (Real.exp_pos u)]
        exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
      rw [Real.norm_eq_abs]; dsimp [h, M]; rw [abs_le]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> linarith
    -- Upper bound from [log x, log x + log(1 + δ)]
    have hupper : psi3 x / x < 1 / 2 + ε := by
      have hmono_int : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) ≤
          ∫ u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)), h u := by
        have hconst : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) =
            ∫ _u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)),
              (psi3 x / ((1 + δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hhint _ _ (by linarith)) fun u hu => ?_
        dsimp [h]
        have h1 : x ≤ Real.exp u := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.1
        have h2 : Real.exp u ≤ (1 + δ) * x := by
          have : Real.exp (Real.log x + Real.log (1 + δ)) = (1 + δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.2
        have hdiv : psi3 x / ((1 + δ) * x) ≤ psi3 (Real.exp u) / Real.exp u := by
          calc psi3 x / ((1 + δ) * x) ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (Real.exp_pos u) h2
            _ ≤ psi3 (Real.exp u) / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
        linarith
      rw [Real.dist_eq, sub_zero] at hxhi
      have hlt_int := (abs_lt.mp hxhi).2
      have hstep : psi3 x / ((1 + δ) * x) - 1 / 2 < ε / 4 := by
        have : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) < Real.log (1 + δ) * (ε / 4) :=
          lt_of_le_of_lt hmono_int hlt_int
        exact lt_of_mul_lt_mul_left this hlog_hi.le
      have hmul : psi3 x / x < (1 + δ) * (1 / 2 + ε / 4) := by
        have : psi3 x / ((1 + δ) * x) = (psi3 x / x) / (1 + δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (div_lt_iff₀ (by linarith : 0 < 1 + δ)).mp (by linarith : (psi3 x / x) / (1 + δ) < 1 / 2 + ε / 4)
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    -- Lower bound from [log x + log(1 - δ), log x]
    have hlower : 1 / 2 - ε < psi3 x / x := by
      have hmono_int : ∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u ≤
          (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
        have hconst : (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) =
            ∫ _u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x,
              (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hhint _ _ (by linarith)) intervalIntegrable_const fun u hu => ?_
        dsimp [h]
        have h1 : Real.exp u ≤ x := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.2
        have h2 : (1 - δ) * x ≤ Real.exp u := by
          have : Real.exp (Real.log x + Real.log (1 - δ)) = (1 - δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.1
        have hdiv : psi3 (Real.exp u) / Real.exp u ≤ psi3 x / ((1 - δ) * x) := by
          calc psi3 (Real.exp u) / Real.exp u ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
            _ ≤ psi3 x / ((1 - δ) * x) :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (mul_pos (by linarith) hx_pos) h2
        linarith
      have hxlo' : dist (∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u) 0 <
          (-Real.log (1 - δ)) * (ε / 4) := by
        simpa [add_assoc, add_neg_cancel, add_zero] using hxlo
      rw [Real.dist_eq, sub_zero] at hxlo'
      have hgt_int := (abs_lt.mp hxlo').1
      have hstep : -(ε / 4) < psi3 x / ((1 - δ) * x) - 1 / 2 := by
        have : (-Real.log (1 - δ)) * (-(ε / 4)) < (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          linarith
        exact lt_of_mul_lt_mul_left this hlog_lo.le
      have hmul : (1 - δ) * (1 / 2 - ε / 4) < psi3 x / x := by
        have : psi3 x / ((1 - δ) * x) = (psi3 x / x) / (1 - δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (lt_div_iff₀ (by linarith : 0 < 1 - δ)).mp (by linarith : 1 / 2 - ε / 4 < (psi3 x / x) / (1 - δ))
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev_all

end NewmanPNT
section LandauRamanujan

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real Polynomial

noncomputable def noMod1Ind (n : ℕ) : ℝ := lrH n
lemma noMod1Ind_nonneg (n : ℕ) : 0 ≤ noMod1Ind n := lrH_nonneg n
lemma noMod1Ind_le_one (n : ℕ) : noMod1Ind n ≤ 1 := lrH_le_one n
lemma noMod1Ind_one : noMod1Ind 1 = 1 := lrH_one
lemma noMod1Ind_mul {m n : ℕ} (_hm : m ≠ 0) (_hn : n ≠ 0) :
    noMod1Ind (m * n) = noMod1Ind m * noMod1Ind n := lrH_mul m n
lemma noMod1Ind_prime {p : ℕ} (hp : p.Prime) :
    noMod1Ind p = if p % 4 = 3 then 0 else 1 := lrH_prime_eq hp

/-- Real Dirichlet character mod 4: `1` for `n ≡ 1`, `-1` for `n ≡ 3`, `0` for even `n`. -/
def chi4Real (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4Real_zero : chi4Real 0 = 0 := by simp [chi4Real]
lemma chi4Real_one : chi4Real 1 = 1 := by simp [chi4Real]

lemma chi4Real_mul (m n : ℕ) : chi4Real (m * n) = chi4Real m * chi4Real n := by
  unfold chi4Real
  have hmod : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  rw [hmod]
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

lemma abs_chi4Real_le_one (n : ℕ) : |chi4Real n| ≤ 1 := by
  unfold chi4Real; split_ifs <;> norm_num

/-- Completely multiplicative real Dirichlet summand `n ↦ noMod1Ind n * n^(-σ)`. -/
noncomputable def noMod1PowHom {σ : ℝ} (hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := noMod1Ind n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  map_one' := by simp [noMod1Ind_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    rw [noMod1Ind_mul hm hn, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Completely multiplicative real Dirichlet summand `n ↦ chi4Real n * n^(-σ)`. -/
noncomputable def chi4PowHom {σ : ℝ} (_hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := chi4Real n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [chi4Real_zero]
  map_one' := by simp [chi4Real_one]
  map_mul' m n := by
    rw [chi4Real_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Dirichlet series `F(σ) = ∑' n, a(n) * n^(-σ)`. -/
noncomputable def F_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, noMod1Ind n * (n : ℝ) ^ (-σ)

/-- Dirichlet L-series `L(σ, χ₄) = ∑' n, χ₄(n) * n^(-σ)`. -/
noncomputable def L4_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, chi4Real n * (n : ℝ) ^ (-σ)

lemma summable_noMod1PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖noMod1PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |noMod1Ind n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (noMod1Ind_le_one n)

lemma summable_chi4PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖chi4PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |chi4Real n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (abs_chi4Real_le_one n)

/-- Factor of the convergent `q ≡ 3 mod 4` quadratic Euler product `P₃(σ)`. -/
noncomputable def P3_term (σ : ℝ) (q : ℕ) : ℝ :=
  if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1

/-- Convergent Euler product `P₃(σ) = ∏'_{q ≡ 3 mod 4} (1 - q^{-2σ})⁻¹`. -/
noncomputable def P3_prod (σ : ℝ) : ℝ :=
  ∏' q : ℕ, P3_term σ q

lemma P3_prod_one_eq :
    P3_prod 1 = ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1 := by
  unfold P3_prod P3_term
  congr 1; ext q
  split_ifs
  · rw [mul_one, Real.rpow_two]
  · rfl

lemma P3_term_pos {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) : 0 < P3_term σ q := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by
        have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hpow : (9 : ℝ) ≤ (q : ℝ) ^ (2 * σ) := by
      calc (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq3 (by norm_num)
        _ ≤ (q : ℝ) ^ (2 * σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hinv : ((q : ℝ) ^ (2 * σ))⁻¹ ≤ 1 / 9 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpow
    exact inv_pos.mpr (by linarith)
  · exact zero_lt_one

lemma P3_log_bounds {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) :
    0 ≤ Real.log (P3_term σ q) ∧ Real.log (P3_term σ q) ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hpow_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * σ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set x : ℝ := ((q : ℝ) ^ (2 * σ))⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (lt_of_lt_of_le hq2_pos hpow_ge)
    have hx_le_q2 : x ≤ ((q : ℝ) ^ 2)⁻¹ := inv_anti₀ hq2_pos hpow_ge
    have hx_half : x ≤ 1 / 2 := by
      have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      calc x ≤ ((q : ℝ) ^ 2)⁻¹ := hx_le_q2
        _ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
        _ ≤ 1 / 2 := by norm_num
    have h1mx : 0 < 1 - x := by linarith
    have hinv_ge : 1 ≤ (1 - x)⁻¹ := one_le_inv₀ h1mx |>.mpr (by linarith)
    constructor
    · exact Real.log_nonneg hinv_ge
    · calc Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
        _ = x / (1 - x) := by field_simp [h1mx.ne']; ring
        _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by linarith)
        _ = 2 * x := by ring
        _ ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by linarith
  · rw [Real.log_one]
    exact ⟨le_rfl, by positivity⟩

lemma summable_log_P3_term {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun q : ℕ => Real.log (P3_term σ q)) := by
  have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  exact hdom.of_nonneg_of_le (fun q => (P3_log_bounds hσ q).1) (fun q => (P3_log_bounds hσ q).2)

lemma P3_prod_eq_exp_tsum {σ : ℝ} (hσ : 1 ≤ σ) :
    P3_prod σ = Real.exp (∑' q : ℕ, Real.log (P3_term σ q)) :=
  (Real.rexp_tsum_eq_tprod (P3_term_pos hσ) (summable_log_P3_term hσ)).symm

lemma P3_prod_pos {σ : ℝ} (hσ : 1 ≤ σ) : 0 < P3_prod σ := by
  rw [P3_prod_eq_exp_tsum hσ]; exact Real.exp_pos _

lemma tendsto_P3_partial {σ : ℝ} (hσ : 1 ≤ σ) :
    Tendsto (fun N : ℕ => ∏ q ∈ range N, P3_term σ q) atTop (𝓝 (P3_prod σ)) := by
  have hprod : HasProd (P3_term σ) (P3_prod σ) := by
    rw [P3_prod_eq_exp_tsum hσ]
    exact Real.hasProd_of_hasSum_log (P3_term_pos hσ) (summable_log_P3_term hσ).hasSum
  exact hprod.tendsto_prod_nat

lemma tendsto_P3_prod_one : Tendsto P3_prod (𝓝[>] (1 : ℝ)) (𝓝 (P3_prod 1)) := by
  have hsum_lim : Tendsto (fun σ : ℝ => ∑' q : ℕ, Real.log (P3_term σ q))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' q : ℕ, Real.log (P3_term 1 q))) := by
    have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
    refine tendsto_tsum_of_dominated_convergence hdom (fun q => ?_) ?_
    · unfold P3_term
      split_ifs with hq
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
          exact_mod_cast this
        have h1_pos : 0 < 1 - ((q : ℝ) ^ (2 * (1 : ℝ)))⁻¹ := by
          rw [mul_one, Real.rpow_two]
          have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
          have : ((q : ℝ) ^ 2)⁻¹ ≤ 9⁻¹ := inv_anti₀ (by norm_num) h9
          linarith
        have hc : ContinuousAt (fun σ : ℝ => Real.log ((1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹)) 1 := by
          refine ContinuousAt.log ?_ (inv_ne_zero h1_pos.ne')
          refine ContinuousAt.inv₀ ?_ h1_pos.ne'
          refine continuousAt_const.sub (ContinuousAt.inv₀ ?_ (Real.rpow_pos_of_pos hq_pos _).ne')
          exact ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id) (Or.inl hq0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ q
      have hσ1 : 1 ≤ σ := le_of_lt hσ
      rw [Real.norm_of_nonneg (P3_log_bounds hσ1 q).1]
      exact (P3_log_bounds hσ1 q).2
  have hexp_lim := (Real.continuous_exp.continuousAt.tendsto.comp hsum_lim)
  rw [← P3_prod_eq_exp_tsum le_rfl] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (P3_prod_eq_exp_tsum (le_of_lt hσ)).symm

/-- Exact real Euler-product identity for `σ > 1`:
`F(σ)² * P₃(σ) = (1 - 2^{-σ})⁻¹ * Re(ζ(σ)) * L(σ, χ₄)`. -/
theorem euler_identity_real {σ : ℝ} (hσ : 1 < σ) :
    F_series σ ^ 2 * P3_prod σ =
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (riemannZeta (σ : ℂ)).re * L4_series σ := by
  have hσ0 : 0 < σ := by linarith
  have hF_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - noMod1Ind p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (F_series σ)) := by
    simpa [F_series, noMod1PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_noMod1PowHom hσ)
  have hL_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - chi4Real p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (L4_series σ)) := by
    simpa [L4_series, chi4PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_chi4PowHom hσ)
  have hZ_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 ((riemannZeta (σ : ℂ)).re)) := by
    have hZ_c := Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_eulerProduct (by simpa using hσ : 1 < (σ : ℂ).re))
    refine hZ_c.congr fun N => ?_
    have hprod_eq : ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcp : (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (p : ℂ) ^ (-(σ : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]; simp
      rw [← hcp]
    change (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹).re = _
    rw [hprod_eq, Complex.ofReal_re]
  have hP3_lim := tendsto_P3_partial hσ.le
  have hLHS := (hF_lim.pow 2).mul hP3_lim
  have hRHS := ((tendsto_const_nhds (x := (1 - (2 : ℝ) ^ (-σ))⁻¹)).mul hZ_lim).mul hL_lim
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with N hN
  -- Rewrite P3 partial product as a product over primesBelow N
  have hP3_eq : ∏ q ∈ range N, P3_term σ q =
      ∏ p ∈ Nat.primesBelow N, if p % 4 = 3 then (1 - ((p : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1 := by
    rw [Nat.primesBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun q _ => ?_
    unfold P3_term
    by_cases hp : q.Prime <;> by_cases h3 : q % 4 = 3 <;> simp [hp, h3]
  rw [hP3_eq]
  have h2_mem : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  -- Pull the (1 - 2^{-σ})⁻¹ factor inside the product at p = 2
  have h2_factor : (1 - (2 : ℝ) ^ (-σ))⁻¹ =
      ∏ p ∈ Nat.primesBelow N, if p = 2 then (1 - (2 : ℝ) ^ (-σ))⁻¹ else 1 := by
    rw [Finset.prod_ite_eq', if_pos h2_mem]
  rw [h2_factor, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hps_lt1 : (p : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have h1lt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) hσ0
    exact inv_lt_one_of_one_lt₀ h1lt
  have h1m_ne : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have h1p_ne : 1 + (p : ℝ) ^ (-σ) ≠ 0 := by
    have : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp_pos _
    linarith
  have h2pow : ((p : ℝ) ^ (2 * σ))⁻¹ = ((p : ℝ) ^ (-σ)) ^ 2 := by
    rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [noMod1Ind_prime hpr]
  by_cases hp2 : p = 2
  · subst hp2
    have hc2 : chi4Real 2 = 0 := by unfold chi4Real; norm_num
    simp [hc2, sq]
  · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have hc1 : chi4Real p = 1 := by unfold chi4Real; simp [h1]
      have hne3 : p % 4 ≠ 3 := by omega
      simp only [if_neg hp2, if_neg hne3, hc1, one_mul, mul_one]
      ring
    · have hc3 : chi4Real p = -1 := by unfold chi4Real; simp [h3]
      simp only [if_neg hp2, if_pos h3, hc3, zero_mul, sub_zero, inv_one, one_pow, one_mul,
        neg_mul, sub_neg_eq_add]
      rw [h2pow]
      have hfac : 1 - ((p : ℝ) ^ (-σ)) ^ 2 = (1 - (p : ℝ) ^ (-σ)) * (1 + (p : ℝ) ^ (-σ)) := by ring
      rw [hfac, mul_inv]

/-- The constant for integers free of prime factors `3 mod 4`. -/
noncomputable def zeroCutoffConstant : ℝ := 1 / Real.sqrt (2 * P3_prod 1)

lemma zeroCutoffConstant_pos : 0 < zeroCutoffConstant := by
  have := P3_prod_pos (le_refl (1 : ℝ))
  unfold zeroCutoffConstant
  positivity

lemma chi4Real_two_mul (k : ℕ) : chi4Real (2 * k) = 0 := by
  have h4 : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
  unfold chi4Real; rcases h4 with h | h <;> simp [h]

lemma chi4Real_two_mul_add_one (k : ℕ) : chi4Real (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chi4Real
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : (2 * (j + j) + 1) % 4 = 1 := by omega
    rw [if_pos h1, show j + j = 2 * j by omega, pow_mul]; norm_num
  · have h3 : (2 * (2 * j + 1) + 1) % 4 = 3 := by omega
    have hne1 : (2 * (2 * j + 1) + 1) % 4 ≠ 1 := by omega
    rw [if_neg hne1, if_pos h3, pow_succ, pow_mul]; norm_num

/-- Exact alternating-series representation `L4(σ) = ∑' k, (-1)^k * (2k+1)^{-σ}` for `σ > 1`. -/
lemma L4_series_eq_tsum_odd {σ : ℝ} (hσ : 1 < σ) :
    L4_series σ = ∑' k : ℕ, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
  unfold L4_series
  have hsum : Summable (fun n : ℕ => chi4Real n * (n : ℝ) ^ (-σ)) :=
    (summable_chi4PowHom hσ).of_norm
  have hodd_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) := by
    refine Summable.of_norm ?_
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hfin : ∀ N : ℕ, ∑ n ∈ range (2 * N), chi4Real n * (n : ℝ) ^ (-σ) =
      ∑ k ∈ range N, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, chi4Real_two_mul, zero_mul, add_zero, chi4Real_two_mul_add_one]
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hL := hsum.hasSum.tendsto_sum_nat.comp h2N
  have hR := hodd_sum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (hL.congr fun N => hfin N) hR

/-- Elementary alternating-series bounds: for antitone summable `a`, `0 ≤ ∑' (-1)^k a_k ≤ a_0`. -/
lemma alternating_tsum_bounds {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sum : Summable a) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ∧ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * a k) := by
    refine Summable.of_norm ?_
    refine ha_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (ha_nn k)]
  have heven_ge0 : ∀ N : ℕ, 0 ≤ ∑ k ∈ range (2 * N), (-1 : ℝ) ^ k * a k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N ≤ 2 * N + 1)]
  have hodd_lea0 : ∀ N : ℕ, ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * a k ≤ a 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N + 1 ≤ 2 * N + 1 + 1)]
  have hlim := hterm_sum.hasSum.tendsto_sum_nat
  constructor
  · exact ge_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall heven_ge0)
  · exact le_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall hodd_lea0)

/-- Uniform alternating-series remainder bound for `L4_series σ` (`σ > 1`). -/
lemma abs_L4_sub_partial_le {σ : ℝ} (hσ : 1 < σ) (m : ℕ) :
    |L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)| ≤
      1 / ((4 * m + 1 : ℕ) : ℝ) := by
  let u : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  have hu_pos : ∀ k, 0 < u k := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hu_anti : Antitone u := by
    intro a b hab
    dsimp [u]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * a + 1 ≤ 2 * b + 1))
        (by linarith))
  have hu_sum : Summable u := by
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun k => (hu_pos k).le) fun k => ?_
    dsimp [u]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * u k) := by
    refine Summable.of_norm ?_
    refine hu_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hu_pos k).le]
  have hdiff : L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * u k =
      ∑' k : ℕ, (-1 : ℝ) ^ k * u (k + 2 * m) := by
    rw [L4_series_eq_tsum_odd hσ, ← hterm_sum.sum_add_tsum_nat_add (2 * m)]
    have hsign : ∀ k : ℕ, (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := fun k => by
      rw [pow_add, pow_mul]; norm_num
    simp_rw [hsign]; ring
  rw [hdiff]
  have hb := alternating_tsum_bounds
    (fun a b hab => hu_anti (by omega : a + 2 * m ≤ b + 2 * m))
    (fun k => (hu_pos (k + 2 * m)).le)
    ((summable_nat_add_iff (2 * m)).mpr hu_sum)
  have hu_le : u (0 + 2 * m) ≤ 1 / ((4 * m + 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [zero_add, show 2 * (2 * m) + 1 = 4 * m + 1 by omega, Real.rpow_neg (by positivity), one_div]
    have hge1 : (1 : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * m + 1)
    have hpow : ((4 * m + 1 : ℕ) : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) ^ σ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 hσ.le
    exact inv_anti₀ (by positivity) hpow
  rw [abs_of_nonneg hb.1]
  exact le_trans hb.2 hu_le

/-- `L(σ, χ₄) → π / 4` as `σ → 1+`, proved directly from Leibniz's series + uniform alternating tail! -/
lemma tendsto_L4_series_pi_div_four :
    Tendsto L4_series (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hleib : Tendsto (fun m : ℕ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) :=
    Real.tendsto_sum_pi_div_four.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hleib) (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (3 / ε)
  let m : ℕ := max m₁ m₂
  have htail : 1 / ((4 * m + 1 : ℕ) : ℝ) < ε / 3 := by
    have hm_gt : 3 / ε < ((4 * m + 1 : ℕ) : ℝ) := by
      have : (m₂ : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (le_trans (le_max_right m₁ m₂) (by omega : m ≤ 4 * m + 1))
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ))]
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hleib_m : |∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4| < ε / 3 := by
    have := hm₁ m (le_max_left m₁ m₂)
    rwa [Real.dist_eq] at this
  have hfin_lim : Tendsto (fun σ : ℝ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
    refine tendsto_finsetSum (range (2 * m)) fun k _ => ?_
    have hc : ContinuousAt (fun σ : ℝ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) 1 :=
      ContinuousAt.mul continuousAt_const
        (ContinuousAt.rpow continuousAt_const continuousAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin_ev : ∀ᶠ σ in 𝓝[>] (1 : ℝ),
      |(∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
       (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))| < ε / 3 := by
    have hlim := (Metric.tendsto_nhds.mp hfin_lim) (ε / 3) (by positivity)
    filter_upwards [hlim] with σ hσ
    rw [Real.dist_eq] at hσ
    have heq : ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) =
        ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]; push_cast; rfl
    rwa [heq] at hσ
  filter_upwards [self_mem_nhdsWithin, hfin_ev] with σ hσ hfin
  rw [Real.dist_eq]
  have h1 := abs_L4_sub_partial_le hσ m
  set A := L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  set B := (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
      (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
  set C := ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4
  have hsum_abc : L4_series σ - Real.pi / 4 = A + B + C := by dsimp [A, B, C]; ring
  rw [hsum_abc]
  have ht1 := abs_add_le (A + B) C
  have ht2 := abs_add_le A B
  linarith

/-- Key Laplace/Dirichlet asymptotic: `√s * F(1 + s) → √π * zeroCutoffConstant` as `s → 0+`. -/
theorem tendsto_sqrt_mul_F :
    Tendsto (fun s : ℝ => Real.sqrt s * F_series (1 + s))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt Real.pi * zeroCutoffConstant)) := by
  have hshift : Tendsto (fun s : ℝ => (1 : ℝ) + s) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hid
    · filter_upwards [self_mem_nhdsWithin] with s hs; simp [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp hs]
  have hzeta_real : Tendsto (fun σ : ℝ => (σ - 1) * (riemannZeta (σ : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have := congr_arg Complex.re heq
      simp at this; linarith [Set.mem_Ioi.mp hσ]
    have hres := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hmap)
    simpa [Function.comp_def] using hres
  have htwo_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
    have hc : ContinuousAt (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) 1 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      exact continuousAt_const.sub (ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by norm_num)))
    have hval : (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ = 2 := by norm_num
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [hval] at h1
  have hnum_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * L4_series σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (2 * 1 * (Real.pi / 4))) :=
    (htwo_lim.mul hzeta_real).mul tendsto_L4_series_pi_div_four
  have hP_pos : 0 < P3_prod 1 := P3_prod_pos le_rfl
  have hsq_lim : Tendsto (fun σ : ℝ => (σ - 1) * F_series σ ^ 2)
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 * 1 * (Real.pi / 4)) / P3_prod 1)) := by
    have hdiv := hnum_lim.div tendsto_P3_prod_one hP_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [Pi.div_apply]
    have hP0 : P3_prod σ ≠ 0 := (P3_prod_pos (le_of_lt hσ)).ne'
    have heul := euler_identity_real hσ
    have hmul : (σ - 1) * (F_series σ ^ 2 * P3_prod σ) =
        (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * L4_series σ := by
      rw [heul]; ring
    rw [← hmul]
    field_simp [hP0]
  have hsq_s := hsq_lim.comp hshift
  have hsqrt_s := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_s
  have htarget : Real.sqrt ((2 * 1 * (Real.pi / 4)) / P3_prod 1) = Real.sqrt Real.pi * zeroCutoffConstant := by
    unfold zeroCutoffConstant
    have hrew : (2 * 1 * (Real.pi / 4)) / P3_prod 1 = Real.pi / (2 * P3_prod 1) := by
      field_simp [hP_pos.ne']
      ring
    rw [hrew, Real.sqrt_div Real.pi_pos.le, mul_one_div]
  rw [htarget] at hsqrt_s
  refine hsqrt_s.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hF_nn : 0 ≤ F_series (1 + s) :=
    tsum_nonneg fun n => mul_nonneg (noMod1Ind_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simp only [Function.comp_def, add_sub_cancel_left]
  rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hF_nn]
/-! ### Part 4.3: Karamata's 1931 Real Tauberian Theorem for `∑_{n ≤ X} a(n) / n` -/

/-- Harmonic weight `w(n) = a(n) / n` for `n ≥ 1`, `0` for `n = 0`. -/
noncomputable def noMod1Harm (n : ℕ) : ℝ :=
  if n = 0 then 0 else noMod1Ind n / (n : ℝ)

lemma noMod1Harm_nonneg (n : ℕ) : 0 ≤ noMod1Harm n := by
  unfold noMod1Harm; split_ifs
  · exact le_rfl
  · exact div_nonneg (noMod1Ind_nonneg n) (Nat.cast_nonneg n)

lemma F_series_eq_tsum_harm_exp {s : ℝ} (hs : 0 < s) :
    F_series (1 + s) = ∑' n : ℕ, noMod1Harm n * Real.exp (-s * Real.log n) := by
  unfold F_series
  congr 1; ext n
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

lemma summable_noMod1Harm_mul_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => noMod1Harm n * Real.exp (-s * Real.log n)) := by
  have hsum := (summable_noMod1PowHom (by linarith : 1 < 1 + s)).of_norm
  refine hsum.congr fun n => ?_
  change noMod1Ind n * (n : ℝ) ^ (-(1 + s)) = noMod1Harm n * Real.exp (-s * Real.log n)
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

/-- Moment identity for every monomial `x^k`:
`√s * ∑' n, w(n) * e^{-(k+1) s log n} → zeroCutoffConstant * ∫_0^∞ u^{-1/2} e^{-u} (e^{-u})^k du`. -/
lemma karamata_monomial (k : ℕ) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k = Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1) := by
    have hrew : ∀ u : ℝ, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k =
        u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, mul_assoc]
      congr 1
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hk_pos, Real.Gamma_one_half_eq, Real.div_rpow zero_le_one hk_pos.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [hint]
  have hscale : Tendsto (fun s : ℝ => ((k : ℝ) + 1) * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul hid
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hk_pos hs
  have hcomp := (tendsto_sqrt_mul_F.comp hscale).const_mul (1 / Real.sqrt ((k : ℝ) + 1))
  have hlim_eq : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt Real.pi * zeroCutoffConstant) =
      zeroCutoffConstant * (Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1)) := by ring
  rw [hlim_eq] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hks_pos : 0 < ((k : ℝ) + 1) * s := mul_pos hk_pos hs_pos
  simp only [Function.comp_def]
  rw [F_series_eq_tsum_harm_exp hks_pos, Real.sqrt_mul hk_pos.le]
  have hsq_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hpref : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt s) = Real.sqrt s := by
    field_simp [hsq_ne]
  rw [← mul_assoc, hpref]
  congr 1; congr 1; ext n; congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- Karamata limit for any real polynomial `P : ℝ[X]`. -/
lemma karamata_polynomial (P : ℝ[X]) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)))) := by
  have hint_mono : ∀ k : ℕ, IntegrableOn (fun u : ℝ =>
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) (Set.Ioi 0) volume := by
    intro k
    have hdom : IntegrableOn (fun u : ℝ => u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-u)) (Set.Ioi 0) volume :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun u _ => mul_comm _ _) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)
        (volume.restrict (Set.Ioi 0)) :=
      (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        ((Real.continuous_exp.measurable.comp measurable_id.neg).pow_const k)).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
    have hu_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) := Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _
    rw [Real.norm_of_nonneg (by positivity), show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    exact mul_le_of_le_one_right (mul_nonneg hu_nn (Real.exp_pos _).le)
      (pow_le_one₀ (Real.exp_pos _).le hexp_le1)
  have hfin_lim : Tendsto (fun s : ℝ => ∑ k ∈ P.support, P.coeff k *
      (Real.sqrt s * ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k))) :=
    tendsto_finsetSum P.support fun k _ => (karamata_monomial k).const_mul (P.coeff k)
  have hRHS_eq : ∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)) := by
    have h1 : ∀ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
        zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
          P.coeff k * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) := by
      intro k _; rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum P.support
      (fun k _ => (hint_mono k).const_mul (P.coeff k))]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hRHS_eq] at hfin_lim
  refine hfin_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ =>
      P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))) := by
    intro k
    have hbase := summable_noMod1Harm_mul_exp (mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hs_pos)
    refine (hbase.mul_left (P.coeff k)).congr fun n => ?_
    congr 1; congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hLHS1 : ∑ k ∈ P.support, P.coeff k * (Real.sqrt s *
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) = Real.sqrt s * ∑ k ∈ P.support,
        ∑' n : ℕ, P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]; ring
  rw [hLHS1, ← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  congr 1; congr 1; ext n
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Helper: `∫ u in Ioc 0 1, u ^ (-1/2) = 2`. -/
lemma integral_rpow_neg_half_Ioc_zero_one :
    ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -1 / 2) (Or.inl (by norm_num))
  simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

lemma karamata_dom_int :
    IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioi 0) volume := by
  have h1 := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
    (fun u _ => mul_comm _ _) measurableSet_Ioi
  refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]

lemma karamata_dom_val :
    ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) = Real.sqrt Real.pi := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1) (by norm_num) zero_lt_one
  have hrew : (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) =
      (fun u : ℝ => u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u))) := by
    ext u; rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, one_mul]
  rw [hrew, h1, Real.Gamma_one_half_eq]
  norm_num

/-- Upper Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_upper_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PUp : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (if Real.exp (-1) ≤ x then x⁻¹ else 0) ≤ PUp.eval x) ∧
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 * zeroCutoffConstant + ε / 2 := by
  have hC_pos : 0 < zeroCutoffConstant := zeroCutoffConstant_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_up : Tendsto (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) 0 := by
      refine continuousAt_const.mul ((ContinuousAt.log (continuousAt_const.sub continuousAt_id)
        (by simp [Real.exp_ne_zero])).neg.sub continuousAt_const)
    have h0 : Real.exp 1 * (-Real.log (e1 - 0) - 1) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < e1 / 2 ∧
      Real.exp 1 * (-Real.log (e1 - δ) - 1) < ε / (4 * zeroCutoffConstant) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < e1 / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h3 := hlim_up.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    filter_upwards [self_mem_nhdsWithin, h1, h3] with δ h0 ha hc
    exact ⟨h0, ha, hc⟩
  obtain ⟨δ, hδ_pos, hδ_e1, herr_up⟩ := hev_δ.exists
  let gUp : ℝ → ℝ := fun x =>
    if x ≤ e1 - δ then 0
    else if x ≤ e1 then Real.exp 1 * ((x - (e1 - δ)) / δ)
    else x⁻¹
  have hgUp_nn : ∀ x : ℝ, 0 < x → 0 ≤ gUp x := fun x hx => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgUp_le_e : ∀ x : ℝ, 0 < x → gUp x ≤ Real.exp 1 := fun x _ => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (Real.exp_pos 1).le
        _ = Real.exp 1 := mul_one _
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (le_of_not_ge h2)
  have hgUp_cont : ContinuousOn gUp (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min (Real.exp 1 * ((x - (e1 - δ)) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gUp]
    split_ifs with hx1 hx2
    · have hle0 : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 - δ < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) :=
        mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ x⁻¹ := by
        have hfrac : (x - (e1 - δ)) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have he_inv : Real.exp 1 ≤ x⁻¹ := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ (by linarith) hx2
        calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
              mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
          _ = Real.exp 1 := mul_one _
          _ ≤ x⁻¹ := he_inv
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := by
        have hfrac : 1 ≤ (x - (e1 - δ)) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ Real.exp 1 := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ he1_pos hgt.le
        calc x⁻¹ ≤ Real.exp 1 := hinv_le
          _ = Real.exp 1 * 1 := (mul_one _).symm
          _ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgu_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (if e1 ≤ x then x⁻¹ else 0) ≤ gUp x := fun x _ => by
    dsimp [gUp]
    by_cases h1 : x ≤ e1 - δ
    · have hne : ¬ e1 ≤ x := by linarith
      simp [h1, hne]
    · by_cases h2 : x ≤ e1
      · by_cases h3 : e1 ≤ x
        · have hx_eq : x = e1 := le_antisymm h2 h3
          subst hx_eq
          simp only [if_neg h1, if_pos le_rfl, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
          simp [e1, Real.exp_neg]
        · simp only [if_neg h1, if_pos h2, if_neg h3]
          exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      · have h3 : e1 ≤ x := le_of_not_ge h2
        simp [h1, h2, h3]
  have hint_up : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gUp :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgUp_nn _ (Real.exp_pos (-u))
      have hle := hgUp_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gUp_le : ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤ 2 + ε / (4 * zeroCutoffConstant) := by
    let b : ℝ := -Real.log (e1 - δ)
    have hb_gt1 : 1 < b := by
      have hlt : Real.log (e1 - δ) < -1 := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log (by linarith) (by linarith)
      dsimp [b]; linarith
    have hint_Ioc01 := hint_up.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) 1) => hu.1)
    have hint_Ioi1 := hint_up.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_Ioc1b := hint_Ioi1.mono_set (fun u (hu : u ∈ Set.Ioc (1 : ℝ) b) => hu.1)
    have hint_Ioib := hint_Ioi1.mono_set (Set.Ioi_subset_Ioi hb_gt1.le)
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsplit2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 b ∪ Set.Ioi b := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ b; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsub1 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 2 := by
      calc ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            have hge : e1 ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
            have heq_gUp : gUp (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
              dsimp [gUp]; split_ifs with h1 h2
              · exfalso; linarith
              · have hx_eq : Real.exp (-u) = e1 := le_antisymm h2 hge
                rw [hx_eq, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
                simp [e1, Real.exp_neg]
              · rfl
            rw [heq_gUp, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
        _ = 2 := integral_rpow_neg_half_Ioc_zero_one
    have hsub3 : ∫ u in Set.Ioi b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hle : Real.exp (-u) ≤ e1 - δ := by
        rw [← Real.exp_log (by linarith : 0 < e1 - δ)]
        exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
      simp [gUp, hle]
    have hsub2 : ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤ Real.exp 1 * (b - 1) := by
      calc ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          ≤ ∫ _u in Set.Ioc 1 b, Real.exp 1 := by
            refine setIntegral_mono_on hint_Ioc1b (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu1 : 1 ≤ u := hu.1.le
            have hrpow_le1 : u ^ ((-1 / 2 : ℝ)) ≤ 1 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (by norm_num))
            have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hle1 : u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 := by
              calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 * 1 :=
                    mul_le_mul hrpow_le1 hexp_le1 (Real.exp_pos _).le zero_le_one
                _ = 1 := one_mul 1
            calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
                ≤ 1 * Real.exp 1 := mul_le_mul hle1 (hgUp_le_e _ (Real.exp_pos (-u)))
                  (hgUp_nn _ (Real.exp_pos (-u))) zero_le_one
              _ = Real.exp 1 := one_mul _
        _ = Real.exp 1 * (b - 1) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hb_gt1.le, smul_eq_mul, mul_comm]
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc01 hint_Ioi1, hsub1, hsplit2,
      setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
        measurableSet_Ioi hint_Ioc1b hint_Ioib, hsub3, add_zero]
    linarith [herr_up]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PUp, hPUp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gUp x + η) (hgUp_cont.add continuousOn_const) η hη_pos
  refine ⟨PUp, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPUp x hx)).1
    linarith [hgu_ge x hx]
  · have hPUp_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, PUp.eval x ≤ gUp x + 2 * η := fun x hx => by
      have h1 := (abs_lt.mp (hPUp x hx)).2; linarith
    have hint_PUp : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PUp.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PUp.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PUp.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hle : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
        2 * η * Real.sqrt Real.pi := by
      have hrhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) +
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_add hint_up (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hrhs]
      refine setIntegral_mono_on hint_PUp (hint_up.add (karamata_dom_int.const_mul (2 * η)))
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPUp_le _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 + ε / (4 * zeroCutoffConstant) + 2 * η * Real.sqrt Real.pi := by linarith [hle, hint_gUp_le]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Lower Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_lower_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PLo : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, PLo.eval x ≤ (if Real.exp (-1) ≤ x then x⁻¹ else 0)) ∧
      2 * zeroCutoffConstant - ε / 2 ≤ zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
  have hC_pos : 0 < zeroCutoffConstant := zeroCutoffConstant_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_lo : Tendsto (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) 0 := by
      refine continuousAt_const.mul (continuousAt_const.add
        (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [he1_pos.ne'])))
    have h0 : 2 * Real.exp 1 * (1 + Real.log (e1 + 0)) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hlim_loglo : Tendsto (fun δ : ℝ => -Real.log (e1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ => -Real.log (e1 + δ)) 0 :=
      (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [Real.exp_ne_zero])).neg
    have h0 : -Real.log (e1 + 0) = 1 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < (1 - e1) / 2 ∧
      2 * Real.exp 1 * (1 + Real.log (e1 + δ)) < ε / (4 * zeroCutoffConstant) ∧
      (1 / 2 : ℝ) < -Real.log (e1 + δ) := by
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (1 - e1) / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h4 := hlim_lo.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    have h5 := hlim_loglo.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h2, h4, h5] with δ h0 hb hd he
    exact ⟨h0, hb, hd, he⟩
  obtain ⟨δ, hδ_pos, hδ_1me1, herr_lo, hlog_half⟩ := hev_δ.exists
  let gLo : ℝ → ℝ := fun x =>
    if x ≤ e1 then 0
    else if x ≤ e1 + δ then (e1 + δ)⁻¹ * ((x - e1) / δ)
    else x⁻¹
  have hgLo_nn : ∀ x : ℝ, 0 < x → 0 ≤ gLo x := fun x hx => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgLo_le_e : ∀ x : ℝ, 0 < x → gLo x ≤ Real.exp 1 := fun x _ => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · have hinv : (e1 + δ)⁻¹ ≤ Real.exp 1 := by
        rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
        exact inv_anti₀ he1_pos (by linarith)
      calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (inv_nonneg.mpr (by linarith))
        _ = (e1 + δ)⁻¹ := mul_one _
        _ ≤ Real.exp 1 := hinv
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (by linarith [not_le.mp h2])
  have hgLo_cont : ContinuousOn gLo (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min ((e1 + δ)⁻¹ * ((x - e1) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gLo]
    split_ifs with hx1 hx2
    · have hle0 : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) :=
        mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ x⁻¹ := by
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv_le : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) hx2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ = (e1 + δ)⁻¹ := mul_one _
          _ ≤ x⁻¹ := hinv_le
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 + δ < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := by
        have hfrac : 1 ≤ (x - e1) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ (e1 + δ)⁻¹ := inv_anti₀ (by linarith) hgt.le
        calc x⁻¹ ≤ (e1 + δ)⁻¹ := hinv_le
          _ = (e1 + δ)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgl_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x ≤ (if e1 ≤ x then x⁻¹ else 0) := fun x _ => by
    dsimp [gLo]
    by_cases h1 : x ≤ e1
    · rw [if_pos h1]; split_ifs with h3
      · exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    · have h3 : e1 ≤ x := le_of_not_ge h1
      rw [if_neg h1, if_pos h3]
      by_cases h2 : x ≤ e1 + δ
      · rw [if_pos h2]
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) h2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ ≤ x⁻¹ := by linarith
      · rw [if_neg h2]
  have hint_lo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gLo :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgLo_nn _ (Real.exp_pos (-u))
      have hle := hgLo_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gLo_ge : 2 - ε / (4 * zeroCutoffConstant) ≤ ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
    let a : ℝ := -Real.log (e1 + δ)
    have ha_lt1 : a < 1 := by
      have hgt : -1 < Real.log (e1 + δ) := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log he1_pos (by linarith)
      dsimp [a]; linarith
    have ha_half : (1 / 2 : ℝ) < a := hlog_half
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ a; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hint_Ioc0a := hint_lo.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => hu.1)
    have hint_Ioia := hint_lo.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ a))
    have hge_part2 : 0 ≤ ∫ u in Set.Ioi a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
        (Real.exp_pos _).le) (hgLo_nn _ (Real.exp_pos (-u)))
    have hpart1 : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) =
        ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hge : e1 + δ ≤ Real.exp (-u) := by
        rw [← Real.exp_log (by linarith : 0 < e1 + δ)]
        exact Real.exp_le_exp.mpr (by linarith [hu.2])
      have heq_gLo : gLo (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
        dsimp [gLo]; split_ifs with h1 h2
        · exfalso; linarith
        · have hx_eq : Real.exp (-u) = e1 + δ := le_antisymm h2 hge
          rw [hx_eq, show (e1 + δ - e1) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
        · rfl
      rw [heq_gLo, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
    have hdiff_int : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) =
        2 - ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      have hsp : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a ∪ Set.Ioc a 1 := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩; by_cases ha' : u ≤ a; exact Or.inl ⟨h1, ha'⟩; exact Or.inr ⟨lt_of_not_ge ha', h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) := by
        rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
      have hadd := setIntegral_union hdisj measurableSet_Ioc
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => ⟨hu.1, by linarith [hu.2]⟩))
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc a 1) => ⟨by linarith [hu.1], hu.2⟩))
      rw [← hsp, integral_rpow_neg_half_Ioc_zero_one] at hadd
      linarith
    have hgap_le : ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) ≤ 2 * Real.exp 1 * (1 - a) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc a 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      calc ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ))
          ≤ ∫ _u in Set.Ioc a 1, (2 * Real.exp 1 : ℝ) := by
            refine setIntegral_mono_on hu_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu_ge : (1 / 2 : ℝ) ≤ u := by linarith [hu.1]
            have hrpow_le : u ^ ((-1 / 2 : ℝ)) ≤ 2 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              have hsq : (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
                have h1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ u := by norm_num; linarith
                calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
              have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
              norm_num at hinv; exact hinv
            have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
            linarith
        _ = 2 * Real.exp 1 * (1 - a) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ha_lt1.le, smul_eq_mul, mul_comm]
    have h1ma : 1 - a = 1 + Real.log (e1 + δ) := by dsimp [a]; ring
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc0a hint_Ioia, hpart1, hdiff_int]
    rw [h1ma] at hgap_le
    linarith [herr_lo]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PLo, hPLo⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gLo x - η) (hgLo_cont.sub continuousOn_const) η hη_pos
  refine ⟨PLo, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPLo x hx)).2
    linarith [hgl_le x hx]
  · have hPLo_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x - 2 * η ≤ PLo.eval x := fun x hx => by
      have h1 := (abs_lt.mp (hPLo x hx)).1; linarith
    have hint_PLo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PLo.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PLo.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PLo.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hge : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
        2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      have hlhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) -
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_sub hint_lo (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hlhs]
      refine setIntegral_mono_on (hint_lo.sub (karamata_dom_int.const_mul (2 * η))) hint_PLo
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPLo_ge _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : 2 - ε / (4 * zeroCutoffConstant) - 2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      linarith [hge, hint_gLo_ge]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Karamata's 1931 real Tauberian theorem applied to `w(n) = a(n)/n`:
`√s * ∑_{n ≤ exp(1/s)} a(n) / n → 2 * zeroCutoffConstant` as `s → 0+`. -/
theorem karamata_step_limit :
    Tendsto (fun s : ℝ => Real.sqrt s * ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * zeroCutoffConstant)) := by
  let e1 : ℝ := Real.exp (-1)
  let g : ℝ → ℝ := fun x => if e1 ≤ x then x⁻¹ else 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨PUp, hPUp_ge, hI_PUp⟩ := karamata_upper_poly hε
  obtain ⟨PLo, hPLo_le, hI_PLo⟩ := karamata_lower_poly hε
  -- Step 5: Apply karamata_polynomial to PUp and PLo and sandwich the target sum!
  have hev_up := (Metric.tendsto_nhds.mp (karamata_polynomial PUp)) (ε / 2) (by positivity)
  have hev_lo := (Metric.tendsto_nhds.mp (karamata_polynomial PLo)) (ε / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hev_up, hev_lo] with s hs hup hlo
  have hs_pos : 0 < s := hs
  -- Rewrite the finite sum ∑_{n ≤ exp(1/s)} a(n)/n as ∑' n, w(n) * x_n * g(x_n)
  have hsum_eq : ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ) =
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    have hsupp : ∀ n : ℕ, n ∉ Icc 1 ⌊Real.exp (1 / s)⌋₊ →
        noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [noMod1Harm]
      · have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
          by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨hn_ge1, le_of_not_gt hle⟩)
        have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
          have := Nat.lt_floor_add_one (Real.exp (1 / s))
          have h1 : (⌊Real.exp (1 / s)⌋₊ + 1 : ℕ) ≤ n := hgt_fl
          have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hlog_gt : 1 / s < Real.log n := by
          rw [← Real.log_exp (1 / s)]
          exact Real.log_lt_log (Real.exp_pos _) hgt_exp
        have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
          refine Real.exp_lt_exp.mpr ?_
          have := (div_lt_iff₀ hs_pos).mp hlog_gt
          linarith
        rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
        simp
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hn_le : (n : ℝ) ≤ Real.exp (1 / s) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hn).2
    have hlog_le : Real.log n ≤ 1 / s := by
      rw [← Real.log_exp (1 / s)]
      exact Real.log_le_log (Nat.cast_pos.mpr hn_ge1) hn_le
    have hge_e1 : e1 ≤ Real.exp (-s * Real.log n) := by
      refine Real.exp_le_exp.mpr ?_
      have := (le_div_iff₀ hs_pos).mp hlog_le
      linarith
    simp only [noMod1Harm, if_neg hn0, g, if_pos hge_e1,
      mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  -- Summability for the three series at this s > 0
  have hsum_poly : ∀ P : ℝ[X], Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n)))) := by
    intro P
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
    refine ((summable_noMod1Harm_mul_exp hs_pos).mul_left (max M 0)).of_norm_bounded fun n => ?_
    have hn_log : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (noMod1Harm_nonneg n), Real.norm_of_nonneg (Real.exp_pos _).le]
    have hMb := le_trans (hM _ hexp_mem) (le_max_left M 0)
    have hbase_nn : 0 ≤ noMod1Harm n * Real.exp (-s * Real.log n) :=
      mul_nonneg (noMod1Harm_nonneg n) (Real.exp_pos _).le
    calc noMod1Harm n * (Real.exp (-s * Real.log n) * ‖P.eval (Real.exp (-s * Real.log n))‖)
        = (noMod1Harm n * Real.exp (-s * Real.log n)) * ‖P.eval (Real.exp (-s * Real.log n))‖ := by ring
      _ ≤ (noMod1Harm n * Real.exp (-s * Real.log n)) * max M 0 := mul_le_mul_of_nonneg_left hMb hbase_nn
      _ = max M 0 * (noMod1Harm n * Real.exp (-s * Real.log n)) := by ring
  have hsum_g : Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n)))) := by
    refine summable_of_ne_finset_zero (s := Icc 1 ⌊Real.exp (1 / s)⌋₊) fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [noMod1Harm]
    · have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
      have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp (1 / s))
        have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊Real.exp (1 / s)⌋₊ + 1 ≤ n by omega)
        linarith
      have hlog_gt : 1 / s < Real.log n := by
        rw [← Real.log_exp (1 / s)]; exact Real.log_lt_log (Real.exp_pos _) hgt_exp
      have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
        refine Real.exp_lt_exp.mpr ?_; have := (div_lt_iff₀ hs_pos).mp hlog_gt; linarith
      rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
      simp
  have hsand_up : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PUp.eval (Real.exp (-s * Real.log n))) := by
    refine hsum_g.tsum_le_tsum (fun n => ?_) (hsum_poly PUp)
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPUp_ge _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  have hsand_lo : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PLo.eval (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    refine (hsum_poly PLo).tsum_le_tsum (fun n => ?_) hsum_g
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPLo_le _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  rw [Real.dist_eq] at hup hlo ⊢
  rw [hsum_eq, abs_lt]
  have hup2 := (abs_lt.mp hup).2
  have hlo1 := (abs_lt.mp hlo).1
  have hsq_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hle_tot := mul_le_mul_of_nonneg_left hsand_up hsq_nn
  have hge_tot := mul_le_mul_of_nonneg_left hsand_lo hsq_nn
  constructor <;> linarith

lemma lrA_limit :
    Tendsto (fun x : ℝ => lrA x / Real.sqrt (Real.log x)) atTop (𝓝 (2 * zeroCutoffConstant)) := by
  have hs_lim : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact inv_pos.mpr (Real.log_pos hx)
  have hcomp := karamata_step_limit.comp hs_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : (0 : ℝ) < x := by linarith
  change Real.sqrt (Real.log x)⁻¹ * ∑ n ∈ Icc 1 ⌊Real.exp (1 / (Real.log x)⁻¹)⌋₊, noMod1Ind n / (n : ℝ) = _
  have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp; omega
  rw [one_div, inv_inv, Real.exp_log hx_pos, Real.sqrt_inv, inv_mul_eq_div, hI]
  rfl

lemma lrG_mul (m n : ℕ) : lrG (m * n) = lrG m * lrG n := by
  by_cases hm : m = 0
  · subst hm; simp [lrG]
  by_cases hn : n = 0
  · subst hn; simp [lrG]
  have hiff : (∀ p ∈ (m * n).primeFactors, p % 4 = 3) ↔
      (∀ p ∈ m.primeFactors, p % 4 = 3) ∧ (∀ p ∈ n.primeFactors, p % 4 = 3) := by
    rw [Nat.primeFactors_mul hm hn]
    simp only [Finset.mem_union, or_imp, forall_and]
  unfold lrG
  simp only [ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and, hiff]
  split_ifs <;> simp_all

noncomputable def lrGHom : ℕ →*₀ ℝ where
  toFun k := lrG k / (k : ℝ) ^ 2
  map_zero' := by simp [lrG]
  map_one' := by simp [lrG]
  map_mul' m n := by
    rw [lrG_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm]

lemma lrG_prime {p : ℕ} (hp : p.Prime) : lrG p = if p % 4 = 3 then 1 else 0 := by
  unfold lrG
  simp [hp.primeFactors, hp.ne_zero]

lemma lrG_tsum_eq : ∑' k : ℕ, lrG k / (k : ℝ) ^ 2 = P3_prod 1 := by
  have hsum : Summable (fun k : ℕ => ‖lrGHom k‖) := by
    have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    change |lrG k / (k : ℝ) ^ 2| ≤ _
    rw [abs_of_nonneg (div_nonneg (lrG_nonneg k) (by positivity)), ← one_div]
    exact div_le_div_of_nonneg_right (lrG_le_one k) (by positivity)
  have hG : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - lrG p / (p : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (∑' k : ℕ, lrG k / (k : ℝ) ^ 2)) :=
    EulerProduct.eulerProduct_completely_multiplicative hsum
  refine tendsto_nhds_unique hG ((tendsto_P3_partial le_rfl).congr fun N => ?_)
  rw [Nat.primesBelow, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold P3_term
  by_cases hp : p.Prime
  · rw [if_pos hp, lrG_prime hp]
    by_cases h3 : p % 4 = 3
    · simp [hp, h3]
    · simp [hp, h3]
  · simp [hp]

noncomputable def landauK : ℝ := Real.sqrt (P3_prod 1) / Real.sqrt 2

lemma landauK_pos : 0 < landauK := by
  have := P3_prod_pos (le_refl (1 : ℝ))
  unfold landauK
  positivity

lemma landauK_eq : 2 * zeroCutoffConstant / 2 * P3_prod 1 = landauK := by
  have hP := P3_prod_pos (le_refl (1 : ℝ))
  have hs : 0 < Real.sqrt (P3_prod 1) := Real.sqrt_pos.mpr hP
  have h2 : 0 < Real.sqrt 2 := by positivity
  unfold zeroCutoffConstant landauK
  rw [Real.sqrt_mul (by norm_num)]
  have hsq := Real.mul_self_sqrt hP.le
  calc 2 * (1 / (Real.sqrt 2 * Real.sqrt (P3_prod 1))) / 2 * P3_prod 1
      = (Real.sqrt (P3_prod 1) * Real.sqrt (P3_prod 1)) /
          (Real.sqrt 2 * Real.sqrt (P3_prod 1)) := by rw [hsq]; ring
    _ = Real.sqrt (P3_prod 1) / Real.sqrt 2 := by
      rw [mul_div_mul_right _ _ hs.ne']

lemma tendsto_landauK :
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 landauK) := by
  have h := ((Real.continuous_sqrt.tendsto _).comp (tendsto_P3_partial le_rfl)).div_const (Real.sqrt 2)
  refine h.congr fun N => ?_
  change Real.sqrt (∏ q ∈ range N, P3_term 1 q) / Real.sqrt 2 = _
  rw [Real.sqrt_prod _ (fun q _ => (P3_term_pos le_rfl q).le), Finset.prod_filter,
    div_eq_mul_one_div, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold P3_term
  split_ifs with hp
  · have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by have := hp.1.two_le; omega
      exact_mod_cast this
    have hpos : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    rw [mul_one, Real.rpow_two, ← one_div ((p : ℝ) ^ 2), Real.rpow_neg hpos.le, Real.sqrt_inv,
      Real.sqrt_eq_rpow]
  · simp

end LandauRamanujan

section
open Asymptotics Filter Finset Nat Chebyshev ArithmeticFunction
open scoped Topology
open scoped Classical
lemma lr_psi_tendsto :
    Filter.Tendsto (fun y => lrPsi y / y) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hlim := lr_psi_err_tendsto.add tendsto_psi3_div_self
  rw [zero_add] at hlim
  refine hlim.congr fun y => ?_
  change (lrPsi y - psi3 y) / y + psi3 y / y = _
  ring

/-- `B(x)`: the `k`-sum in the two-squares decomposition. -/
noncomputable def lrB (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)

/-- `lrH n = 1` unfolds to the defining condition. -/
lemma lrH_eq_one {n : ℕ} :
    lrH n = 1 ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 := by
  unfold lrH
  by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 <;> simp [h]

/-- `lrG k = 1` unfolds to the defining condition. -/
lemma lrG_eq_one {k : ℕ} :
    lrG k = 1 ↔ k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 := by
  unfold lrG
  by_cases h : k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 <;> simp [h]

/-- `lrH` takes only the values `0` and `1`. -/
lemma lrH_01 (n : ℕ) : lrH n = 0 ∨ lrH n = 1 := by
  unfold lrH
  split_ifs <;> simp

/-- `lrG` takes only the values `0` and `1`. -/
lemma lrG_01 (k : ℕ) : lrG k = 0 ∨ lrG k = 1 := by
  unfold lrG
  split_ifs <;> simp

/-- A product `k ^ 2 * m` with `lrH m = 1` is a sum of two squares
(the `k ^ 2` part always contributes even valuations). -/
lemma lr_sq_mul_mem {k m : ℕ} (hk0 : k ≠ 0) (hm0 : m ≠ 0)
    (hm : lrH m = 1) :
    ∃ a b : ℕ, k ^ 2 * m = a ^ 2 + b ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq3
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqP⟩
  have hqm : ¬ q ∣ m := by
    intro hdvd
    have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hdvd, hm0⟩
    exact (lrH_eq_one.mp hm).2 q hmem hq3
  have h1 : padicValNat q m = 0 := padicValNat.eq_zero_of_not_dvd hqm
  have h2 : padicValNat q (k ^ 2 * m) = 2 * padicValNat q k := by
    rw [padicValNat.mul (pow_ne_zero 2 hk0) hm0, padicValNat.pow, h1, add_zero]
  rw [h2]
  exact ⟨padicValNat q k, by ring⟩

/-- Uniqueness of the `k ^ 2 * m` decomposition. -/
lemma lr_sq_mul_inj {k m k' m' : ℕ} (hk0 : k ≠ 0) (hm0 : m ≠ 0)
    (hk0' : k' ≠ 0) (hm0' : m' ≠ 0)
    (hk : lrG k = 1) (hm : lrH m = 1) (hk' : lrG k' = 1) (hm' : lrH m' = 1)
    (h : k ^ 2 * m = k' ^ 2 * m') : k = k' ∧ m = m' := by
  have hkk : k = k' := by
    apply Nat.eq_of_factorization_eq hk0 hk0'
    intro p
    by_cases hpP : p.Prime
    · have : Fact p.Prime := ⟨hpP⟩
      have hval : padicValNat p (k ^ 2 * m) = padicValNat p (k' ^ 2 * m') := by
        rw [h]
      rw [padicValNat.mul (pow_ne_zero 2 hk0) hm0, padicValNat.pow,
        padicValNat.mul (pow_ne_zero 2 hk0') hm0', padicValNat.pow] at hval
      by_cases hp3 : p % 4 = 3
      · have hvm : padicValNat p m = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hm0⟩
          exact (lrH_eq_one.mp hm).2 p hmem hp3
        have hvm' : padicValNat p m' = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ m'.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hm0'⟩
          exact (lrH_eq_one.mp hm').2 p hmem hp3
        have hkk2 : padicValNat p k = padicValNat p k' := by omega
        rw [Nat.factorization_def _ hpP, Nat.factorization_def _ hpP, hkk2]
      · have hvk : padicValNat p k = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ k.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hk0⟩
          exact hp3 ((lrG_eq_one.mp hk).2 p hmem)
        have hvk' : padicValNat p k' = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ k'.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hk0'⟩
          exact hp3 ((lrG_eq_one.mp hk').2 p hmem)
        rw [Nat.factorization_def _ hpP, Nat.factorization_def _ hpP, hvk, hvk']
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpP,
        Nat.factorization_eq_zero_of_not_prime _ hpP]
  refine ⟨hkk, ?_⟩
  rw [hkk] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hk0') h

/-- Every positive sum of two squares splits as `k ^ 2 * m` with `lrG k = lrH m = 1`. -/
lemma lr_exists_sq_mul {n : ℕ} (hn1 : 1 ≤ n)
    (hsq : ∃ a b : ℕ, n = a ^ 2 + b ^ 2) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m = n := by
  have hn0 : n ≠ 0 := by omega
  have hchar := Nat.eq_sq_add_sq_iff.mp hsq
  set S : Finset ℕ := n.primeFactors.filter (fun p => p % 4 = 3) with hSdef
  set k : ℕ := ∏ p ∈ S, p ^ (n.factorization p / 2) with hkdef
  have hmemS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := Finset.mem_of_mem_filter p hp
    exact ⟨Nat.prime_of_mem_primeFactors hpf, (Finset.mem_filter.mp hp).2⟩
  have heven : ∀ p ∈ S, Even (n.factorization p) := by
    intro p hp
    have hpf : p ∈ n.primeFactors := Finset.mem_of_mem_filter p hp
    have hpp := (hmemS p hp).1
    rw [Nat.factorization_def n hpp]
    exact hchar p hpf (hmemS p hp).2
  have hksq : k ^ 2 = ∏ p ∈ S, p ^ (n.factorization p) := by
    rw [hkdef, pow_two, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨t, ht⟩ := heven p hp
    have hv2 : n.factorization p / 2 = t := by omega
    rw [hv2, ← pow_add, ← ht]
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Nat.prod_factorization_eq_prod_primeFactors] at h
  have hdvd : k ^ 2 ∣ n := by
    have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have h := Finset.prod_sdiff hsub (f := fun p => p ^ (n.factorization p))
    rw [mul_comm] at h
    have h2 : k ^ 2 ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      rw [hksq]
      exact ⟨∏ x ∈ n.primeFactors \ S, x ^ (n.factorization x), h.symm⟩
    rwa [hprod_eq] at h2
  obtain ⟨m, hm⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rw [hkdef]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpp := (hmemS p hp).1
    exact pow_ne_zero _ (ne_of_gt hpp.pos)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkm_eq : k ^ 2 * m = n := hm.symm
  have hm0 : m ≠ 0 := by
    intro hcon
    apply hn0
    calc n = k ^ 2 * m := hm
      _ = 0 := by rw [hcon, mul_zero]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hGk : lrG k = 1 := by
    rw [lrG_eq_one]
    refine ⟨hk0, fun q hq => ?_⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    rw [hkdef] at hqdvd
    obtain ⟨p, hpS, hqp⟩ :=
      (Nat.prime_iff.mp hqP).dvd_finsetProd_iff _ |>.mp hqdvd
    have hqp2 : q ∣ p := hqP.dvd_of_dvd_pow hqp
    have hpP : p.Prime := (hmemS p hpS).1
    have hqp3 : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp2
    rw [hqp3]
    exact (hmemS p hpS).2
  have hHm : lrH m = 1 := by
    rw [lrH_eq_one]
    refine ⟨hm0, fun q hq => ?_⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    intro hq3
    have hmn : m ∣ n := by
      have h := dvd_mul_left m (k ^ 2)
      rwa [hkm_eq] at h
    have hqn : q ∣ n := dvd_trans hqdvd hmn
    have hmem_n : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqn, hn0⟩
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hmem_n, hq3⟩
    have hpow_dvd_k2 : q ^ (n.factorization q) ∣ k ^ 2 := by
      rw [hksq]
      exact Finset.dvd_prod_of_mem _ hqS
    have hpow_dvd_m : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
    have hmul_dvd : q ^ (n.factorization q) * q ^ (m.factorization q) ∣ k ^ 2 * m :=
      mul_dvd_mul hpow_dvd_k2 hpow_dvd_m
    rw [hkm_eq] at hmul_dvd
    rw [← pow_add] at hmul_dvd
    have hle : n.factorization q + m.factorization q ≤ n.factorization q :=
      (Nat.Prime.pow_dvd_iff_le_factorization hqP hn0).mp hmul_dvd
    have hposv : 1 ≤ m.factorization q := by
      have hqdvd1 : q ^ 1 ∣ m := by rwa [pow_one]
      exact (Nat.Prime.pow_dvd_iff_le_factorization hqP hm0).mp hqdvd1
    omega
  exact ⟨k, m, hk1, hm1, hGk, hHm, hkm_eq⟩

/-- Decomposition of the two-squares count: the number of `n ≤ x`, `n ≥ 1`,
that are a sum of two squares equals `B(x)`. -/
lemma lr_twoSq_count_eq {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (Finset.Ioc 0 ⌊x⌋₊)).card : ℝ) = lrB x := by
  classical
  set T : Finset (Σ _ : ℕ, ℕ) := (Finset.Ioc 0 ⌊x⌋₊).sigma
    (fun k => (Finset.Ioc 0 ⌊x⌋₊).filter
      (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)) with hTdef
  have himg : Finset.image (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) T
      = Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
        (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, m⟩, hkm, rfl⟩
      obtain ⟨hkI, hmF⟩ := Finset.mem_sigma.mp hkm
      obtain ⟨hmI, hGk, hHm, hle⟩ := Finset.mem_filter.mp hmF
      obtain ⟨hk0, hkN⟩ := Finset.mem_Ioc.mp hkI
      obtain ⟨hm0, hmN⟩ := Finset.mem_Ioc.mp hmI
      have hk0k : 0 < k := hk0
      have hm0m : 0 < m := hm0
      have hpos : 0 < k ^ 2 * m :=
        Nat.mul_pos (pow_pos hk0k 2) hm0m
      refine ⟨Finset.mem_Ioc.mpr ⟨hpos, hle⟩,
        lr_sq_mul_mem (ne_of_gt hk0k) (ne_of_gt hm0m) hHm⟩
    · rintro ⟨hnI, hsq⟩
      obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hnI
      obtain ⟨k, m, hk1, hm1, hGk, hHm, hkm⟩ := lr_exists_sq_mul hn0 hsq
      have hpos : 0 < k ^ 2 * m := by
        rw [hkm]
        omega
      have hk_le : k ≤ k ^ 2 * m :=
        Nat.le_of_dvd hpos ⟨k * m, by ring⟩
      have hm_le : m ≤ k ^ 2 * m :=
        Nat.le_of_dvd hpos ⟨k ^ 2, by ring⟩
      refine ⟨⟨k, m⟩, ?_, hkm⟩
      rw [hTdef]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hk1, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, ?_⟩, hGk, hHm, ?_⟩⟩
      · exact le_trans hk_le (hkm ▸ hnN)
      · exact le_trans hm_le (hkm ▸ hnN)
      · rw [hkm]
        exact hnN
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) (↑T) := by
    intro a ha b hb hab
    obtain ⟨k, m⟩ := a
    obtain ⟨k', m'⟩ := b
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    obtain ⟨hkI, hmF⟩ := Finset.mem_sigma.mp ha'
    obtain ⟨hmI, hGk, hHm, -⟩ := Finset.mem_filter.mp hmF
    obtain ⟨hkI', hmF'⟩ := Finset.mem_sigma.mp hb'
    obtain ⟨hmI', hGk', hHm', -⟩ := Finset.mem_filter.mp hmF'
    have hk0k : 0 < k := (Finset.mem_Ioc.mp hkI).1
    have hm0m : 0 < m := (Finset.mem_Ioc.mp hmI).1
    have hk0k' : 0 < k' := (Finset.mem_Ioc.mp hkI').1
    have hm0m' : 0 < m' := (Finset.mem_Ioc.mp hmI').1
    have hab' : k ^ 2 * m = k' ^ 2 * m' := hab
    have hk0n : k ≠ 0 := ne_of_gt hk0k
    have hm0n : m ≠ 0 := ne_of_gt hm0m
    have hk0n' : k' ≠ 0 := ne_of_gt hk0k'
    have hm0n' : m' ≠ 0 := ne_of_gt hm0m'
    obtain ⟨hkk, hmm⟩ :=
      lr_sq_mul_inj hk0n hm0n hk0n' hm0n' hGk hHm hGk' hHm' hab'
    subst hkk
    subst hmm
    rfl
  have hcardT : (T.card : ℝ) = lrB x := by
    have hsigma : T.card = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊,
        ((Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)).card := by
      rw [hTdef]
      exact Finset.card_sigma _ _
    have hlrB : lrB x
        = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2) := rfl
    rw [hsigma, Nat.cast_sum, hlrB]
    apply Finset.sum_congr rfl
    intro k hkI
    have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hkI).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk1
    have hcast : ∀ m : ℕ, ((k ^ 2 * m : ℕ) : ℝ) = (k : ℝ) ^ 2 * (m : ℝ) := by
      intro m
      push_cast
      ring
    by_cases hGk : lrG k = 1
    · have hfib : (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)
          = (Finset.Ioc 0 ⌊x / (k : ℝ) ^ 2⌋₊).filter (fun m => lrH m = 1) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hm0, hmN⟩, -, hHm, hle⟩
          have hleR : (k : ℝ) ^ 2 * (m : ℝ) ≤ x := by
            have h1 : ((k ^ 2 * m : ℕ) : ℝ) ≤ x :=
              le_trans (by exact_mod_cast hle) (Nat.floor_le hx)
            rwa [hcast] at h1
          have hmk : (m : ℝ) ≤ x / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ (pow_pos hkpos 2)]
            linear_combination hleR
          exact ⟨⟨hm0, Nat.le_floor hmk⟩, hHm⟩
        · rintro ⟨⟨hm0, hmN'⟩, hHm⟩
          have hmk : (m : ℝ) ≤ x / (k : ℝ) ^ 2 :=
            le_trans (by exact_mod_cast hmN')
              (Nat.floor_le (by positivity))
          have hleR : (k : ℝ) ^ 2 * (m : ℝ) ≤ x := by
            have h2 := (le_div_iff₀ (pow_pos hkpos 2)).mp hmk
            linear_combination h2
          have hle : k ^ 2 * m ≤ ⌊x⌋₊ := by
            apply Nat.le_floor
            rw [hcast]
            exact hleR
          have hkk2 : x / (k : ℝ) ^ 2 ≤ x := by
            apply div_le_self hx
            calc (1 : ℝ) = 1 ^ 2 := by norm_num
              _ ≤ (k : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk1) 2
          have hmN : m ≤ ⌊x⌋₊ := Nat.le_floor (le_trans hmk hkk2)
          exact ⟨⟨hm0, hmN⟩, hGk, hHm, hle⟩
      rw [hfib]
      have hcard : (((Finset.Ioc 0 ⌊x / (k : ℝ) ^ 2⌋₊).filter
          (fun m => lrH m = 1)).card : ℝ) = lrCount (x / (k : ℝ) ^ 2) := by
        have hlrC : lrCount (x / (k : ℝ) ^ 2)
            = ∑ m ∈ Finset.Ioc 0 ⌊x / (k : ℝ) ^ 2⌋₊, lrH m := rfl
        rw [hlrC, ← Finset.sum_boole]
        apply Finset.sum_congr rfl
        intro m _
        rcases lrH_01 m with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hcard, hGk, one_mul]
    · have hGk0 : lrG k = 0 := by
        rcases lrG_01 k with h | h
        · exact h
        · exact absurd h hGk
      have hfib_empty : (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _
        simp [hGk0]
      rw [hfib_empty, Finset.card_empty, Nat.cast_zero, hGk0, zero_mul]
  have h1 : (Finset.filter (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (Finset.Ioc 0 ⌊x⌋₊)).card = T.card := by
    rw [← himg]
    exact Finset.card_image_of_injOn hinj
  rw [h1]
  exact hcardT

lemma lr_A_tendsto :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun x => lrA x / Real.sqrt (Real.log x))
        Filter.atTop (nhds α) :=
  ⟨2 * zeroCutoffConstant, mul_pos two_pos zeroCutoffConstant_pos, lrA_limit⟩

/-- `A(x)` tends to infinity. -/
lemma lr_A_atTop (α : ℝ) (hα : 0 < α)
    (hA : Filter.Tendsto (fun x => lrA x / Real.sqrt (Real.log x))
      Filter.atTop (nhds α)) :
    Filter.Tendsto lrA Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun y : ℝ => y ^ (1/2 : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := h1.comp Real.tendsto_log_atTop
    refine h2.congr' ?_
    filter_upwards with x
    exact (Real.sqrt_eq_rpow _).symm
  have hAev : ∀ᶠ x : ℝ in Filter.atTop, α / 2 ≤ lrA x / Real.sqrt (Real.log x) := by
    have hmem : Set.Ioi (α / 2) ∈ nhds α := Ioi_mem_nhds (by linarith)
    filter_upwards [hA.eventually hmem] with x hx
    exact le_of_lt (Set.mem_Ioi.mp hx)
  have hlogev : ∀ᶠ x : ℝ in Filter.atTop, (1:ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.sqrt (Real.log x) * (α / 2) ≤ lrA x := by
    filter_upwards [hAev, hlogev] with x hx1 hx2
    have hpos : (0:ℝ) < Real.sqrt (Real.log x) :=
      Real.sqrt_pos.mpr (by linarith)
    have h := (le_div_iff₀ hpos).mp hx1
    linarith [h]
  exact Filter.tendsto_atTop_mono' _ hev
    (hsqrt.atTop_mul_const (by linarith))

/-- The log-weighted sum over the natural density:
`(Σ_{n ≤ x} lrH n · log n) / (x · A(x)) → 1 / 2`. -/
lemma lr_L_tendsto :
    Filter.Tendsto
      (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n : ℝ))
        / (x * lrA x))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨α, hαpos, hA⟩ := lr_A_tendsto
  have hAinf := lr_A_atTop α hαpos hA
  have hKpos : (0:ℝ) < Real.log 4 + 4 := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
    linarith
  have hK1 : (1/2 : ℝ) ≤ Real.log 4 + 4 := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
    linarith
  have hK : ∀ y : ℝ, 0 ≤ y → |lrPsi y - y / 2| ≤ (Real.log 4 + 4) * y := by
    intro y hy
    have h1 : 0 ≤ lrPsi y := lrPsi_nonneg y
    have h2 : lrPsi y ≤ (Real.log 4 + 4) * y := lrPsi_le_mul_self hy
    have h3 : (0:ℝ) ≤ y / 2 := by linarith
    have h4 : y / 2 ≤ (Real.log 4 + 4) * y := by
      have hnn := mul_nonneg (sub_nonneg.mpr hK1) hy
      linarith
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevY : ∀ᶠ y : ℝ in Filter.atTop, dist (lrPsi y / y) (1/2) ≤ ε/4 :=
    lr_psi_tendsto.eventually
      (Metric.closedBall_mem_nhds (1/2 : ℝ) (show (0:ℝ) < ε/4 by linarith))
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hevY
  set Y : ℝ := max Y₀ 1 with hYdef
  have hY1 : (1:ℝ) ≤ Y := le_max_right _ _
  have hYpos : (0:ℝ) < Y := by linarith
  have hYrel : ∀ y : ℝ, Y ≤ y → |lrPsi y - y/2| ≤ (ε/4) * y := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hYpos hy
    have h := hY₀ y (le_trans (le_max_left _ _) hy)
    rw [Real.dist_eq] at h
    have hyne : y ≠ 0 := ne_of_gt hy0
    have e : lrPsi y - y/2 = y * (lrPsi y / y - 1/2) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg hy0.le]
    calc y * |lrPsi y / y - 1 / 2| ≤ y * (ε/4) :=
        mul_le_mul_of_nonneg_left h hy0.le
      _ = (ε/4) * y := by ring
  have hBpos : (0:ℝ) < 4 * ((Real.log 4 + 4) * Y) / ε :=
    div_pos (mul_pos (by norm_num) (mul_pos hKpos hYpos)) hε
  have hB : ∀ᶠ x : ℝ in Filter.atTop, 4 * ((Real.log 4 + 4) * Y) / ε ≤ lrA x :=
    hAinf.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop 1, hB] with x hx1 hBA
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hxpos : (0:ℝ) < x := by linarith
  have hApos : (0:ℝ) < lrA x := lt_of_lt_of_le hBpos hBA
  have hxA : (0:ℝ) < x * lrA x := mul_pos hxpos hApos
  have hhalf : x / 2 * lrA x
      = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m * (x / (2 * (m:ℝ))) := by
    have hlrA : lrA x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m / (m:ℝ) := rfl
    rw [hlrA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hdiff : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) - x/2 * lrA x
      = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))) := by
    rw [lr_L_eq, hhalf, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hbig : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊, Y ≤ x/(m:ℝ) →
      |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (ε/4) * (x * (lrH m/(m:ℝ))) := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have h1 := hYrel _ hYm
    have hnn : (0:ℝ) ≤ lrH m := lrH_nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [abs_mul, abs_of_nonneg hnn]
    calc lrH m * |lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))|
        = lrH m * |lrPsi (x/(m:ℝ)) - (x/(m:ℝ))/2| := by rw [e]
      _ ≤ lrH m * ((ε/4) * (x/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = (ε/4) * (x * (lrH m/(m:ℝ))) := by ring
  have hsmall : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊, ¬ Y ≤ x/(m:ℝ) →
      |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (Real.log 4 + 4) * Y := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have hlt : x/(m:ℝ) < Y := lt_of_not_ge hYm
    have hxm0 : (0:ℝ) ≤ x/(m:ℝ) := div_nonneg hx0 hmpos.le
    have h1 := hK _ hxm0
    have hle1 : lrH m ≤ 1 := lrH_le_one m
    have hnn : (0:ℝ) ≤ lrH m := lrH_nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [← e] at h1
    calc |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        = lrH m * |lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))| := by
          rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ 1 * ((Real.log 4 + 4) * (x/(m:ℝ))) :=
          mul_le_mul hle1 h1 (abs_nonneg _) (by norm_num)
      _ = (Real.log 4 + 4) * (x/(m:ℝ)) := one_mul _
      _ ≤ (Real.log 4 + 4) * Y :=
          mul_le_mul_of_nonneg_left hlt.le hKpos.le
  have hbig_sum : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
        |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ))) :=
    le_trans
      (Finset.sum_le_sum (fun m hm =>
        hbig m (Finset.mem_of_mem_filter m hm) ((Finset.mem_filter.mp hm).2)))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun m _ _ => mul_nonneg (show (0:ℝ) ≤ ε/4 by linarith)
          (mul_nonneg hx0
            (div_nonneg (lrH_nonneg m) (Nat.cast_nonneg m)))))
  have hcardx : (((Finset.Ioc 0 ⌊x⌋₊).filter
      (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ) ≤ x := by
    calc (((Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ)
        ≤ (((Finset.Ioc 0 ⌊x⌋₊).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
      _ = (⌊x⌋₊ : ℝ) := by rw [Nat.card_Ioc, Nat.sub_zero]
      _ ≤ x := Nat.floor_le hx0
  have hsmall_sum : ∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
        |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ x * ((Real.log 4 + 4) * Y) :=
    le_trans
      (Finset.sum_le_sum (fun m hm =>
        hsmall m (Finset.mem_of_mem_filter m hm) ((Finset.mem_filter.mp hm).2)))
      (le_trans
        (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
        (mul_le_mul_of_nonneg_right hcardx
          (mul_nonneg hKpos.le hYpos.le)))
  have hsum_le : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) - x/2 * lrA x|
      ≤ (ε/4) * (x * lrA x) + x * ((Real.log 4 + 4) * Y) := by
    rw [hdiff]
    calc |∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        ≤ ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
            |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
              |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|)
          + (∑ m ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
              |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ))))
          + x * ((Real.log 4 + 4) * Y) :=
          _root_.add_le_add hbig_sum hsmall_sum
      _ = (ε/4) * (x * lrA x) + x * ((Real.log 4 + 4) * Y) := by
          congr 1
          calc ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ)))
              = (ε/4) * x * ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (lrH m/(m:ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m _
                ring
            _ = (ε/4) * (x * lrA x) := by
                have hlrA : lrA x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, lrH m/(m:ℝ) := rfl
                rw [hlrA]
                ring
  have e : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) / (x * lrA x) - 1/2
      = ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) - x/2 * lrA x)
        / (x * lrA x) := by
    have hxAne : x * lrA x ≠ 0 := ne_of_gt hxA
    field_simp
  have hBY : (Real.log 4 + 4) * Y / lrA x ≤ ε/4 := by
    rw [div_le_iff₀ hApos]
    have h2 : 4 * ((Real.log 4 + 4) * Y) ≤ lrA x * ε := by
      rwa [div_le_iff₀ hε] at hBA
    linarith [h2]
  have hfin : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) / (x * lrA x)
      - 1/2| ≤ ε/2 := by
    rw [e, abs_div, abs_of_nonneg hxA.le, div_le_iff₀ hxA]
    have h1 : x * ((Real.log 4 + 4) * Y) ≤ (ε/4) * (x * lrA x) := by
      have e2 : x * ((Real.log 4 + 4) * Y)
          = (x * lrA x) * ((Real.log 4 + 4) * Y / lrA x) := by
        have hAne : lrA x ≠ 0 := ne_of_gt hApos
        field_simp
      rw [e2]
      calc (x * lrA x) * ((Real.log 4 + 4) * Y / lrA x)
          ≤ (x * lrA x) * (ε/4) :=
            mul_le_mul_of_nonneg_left hBY hxA.le
        _ = (ε/4) * (x * lrA x) := by ring
    linarith [hsum_le, h1]
  change dist ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) / (x * lrA x))
    (1/2 : ℝ) < ε
  rw [Real.dist_eq]
  linarith [hfin, hε]

/-- For `x ≥ 1`: `∑_{n ≤ x} log (x / n) ≤ x`, via `N!`. -/
lemma lr_log_sum_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x / (n:ℝ)) ≤ x := by
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hNpos : (0:ℝ) < (N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hN1
  have hNnn : (0:ℝ) ≤ (N:ℝ) := le_of_lt hNpos
  have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hIoc : Finset.Ioc 0 N = Finset.Ico 1 (N+1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hlogne : ∀ i ∈ Finset.Ico 1 (N+1), ((i : ℕ):ℝ) ≠ 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hi1)
  have hlogfact : ∑ n ∈ Finset.Ico 1 (N+1), Real.log ((n:ℕ):ℝ)
      = Real.log (((Nat.factorial N : ℕ)):ℝ) := by
    have hprod : (∏ i ∈ Finset.Ico 1 (N+1), ((i:ℕ):ℝ)) = (((Nat.factorial N : ℕ)):ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Finset.prod_Ico_id_eq_factorial N
    rw [← hprod]
    exact (Real.log_prod hlogne).symm
  have hS : ∑ n ∈ Finset.Ioc 0 N, Real.log (x/(n:ℝ))
      = (N:ℝ) * Real.log x - Real.log (((Nat.factorial N : ℕ)):ℝ) := by
    rw [hIoc]
    calc ∑ n ∈ Finset.Ico 1 (N+1), Real.log (x/((n:ℕ):ℝ))
        = ∑ n ∈ Finset.Ico 1 (N+1),
            (Real.log x - Real.log ((n:ℕ):ℝ)) :=
          Finset.sum_congr rfl (fun i hi =>
            Real.log_div (ne_of_gt hxpos) (hlogne i hi))
      _ = (Finset.Ico 1 (N+1)).card • Real.log x
          - ∑ n ∈ Finset.Ico 1 (N+1), Real.log ((n:ℕ):ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const]
      _ = (N:ℝ) * Real.log x - Real.log (((Nat.factorial N : ℕ)):ℝ) := by
          have hcard : (Finset.Ico 1 (N+1)).card = N := by simp [Nat.card_Ico]
          rw [hlogfact, hcard, nsmul_eq_mul]
  have hfact : (N:ℝ) * Real.log (N:ℝ) - Real.log (((Nat.factorial N : ℕ)):ℝ) ≤ (N:ℝ) := by
    have hexp : HasSum (fun n : ℕ => (N:ℝ)^n / (((Nat.factorial n : ℕ)):ℝ))
        (Real.exp (N:ℝ)) := by
      have h : HasSum (fun n : ℕ => (N:ℝ)^n / (((Nat.factorial n : ℕ)):ℝ))
          (NormedSpace.exp (N:ℝ)) :=
        NormedSpace.expSeries_div_hasSum_exp _
      rwa [← Real.exp_eq_exp_ℝ] at h
    have hfact_le : (N:ℝ)^N / (((Nat.factorial N : ℕ)):ℝ) ≤ Real.exp (N:ℝ) := by
      have hle := hexp.summable.sum_le_tsum {N} (fun i _ =>
        div_nonneg (pow_nonneg hNnn _) (Nat.cast_nonneg _))
      rw [Finset.sum_singleton, hexp.tsum_eq] at hle
      exact hle
    have hpos1 : (0:ℝ) < (N:ℝ)^N / (((Nat.factorial N : ℕ)):ℝ) :=
      div_pos (pow_pos hNpos _)
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have h2 := Real.log_le_log hpos1 hfact_le
    rw [Real.log_exp] at h2
    have e : Real.log ((N:ℝ)^N / (((Nat.factorial N : ℕ)):ℝ))
        = (N:ℝ) * Real.log (N:ℝ) - Real.log (((Nat.factorial N : ℕ)):ℝ) := by
      rw [Real.log_div (ne_of_gt (pow_pos hNpos _))
        (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))), Real.log_pow]
    rwa [e] at h2
  have hxd : (N:ℝ) * Real.log (x/(N:ℝ)) ≤ x - (N:ℝ) := by
    have h1 : Real.log (x/(N:ℝ)) ≤ x/(N:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxpos hNpos)
    have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
    have h2 := mul_le_mul_of_nonneg_left h1 hNnn
    have e : (N:ℝ) * (x/(N:ℝ) - 1) = x - (N:ℝ) := by
      rw [mul_sub, mul_one]
      congr 1
      rw [mul_comm]
      exact div_mul_cancel₀ _ hNne
    rwa [e] at h2
  have hsplit : (N:ℝ) * Real.log x
      = (N:ℝ) * Real.log (x/(N:ℝ)) + (N:ℝ) * Real.log (N:ℝ) := by
    have e : Real.log (x/(N:ℝ)) = Real.log x - Real.log (N:ℝ) :=
      Real.log_div (ne_of_gt hxpos) (ne_of_gt hNpos)
    rw [e]
    ring
  linarith [hS, hfact, hxd, hsplit]

/-- Natural density: `H(x) · √(log x) / x → α / 2`. -/
lemma lr_count_tendsto (α : ℝ)
    (hA : Filter.Tendsto (fun x => lrA x / Real.sqrt (Real.log x))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2)) := by
  obtain ⟨α', hα'pos, hA'⟩ := lr_A_tendsto
  have hAinf := lr_A_atTop α' hα'pos hA'
  -- The `J₂` sum and its bounds.
  have hJ2eq : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
      = lrCount x * Real.log x
        - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) := by
    intro x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hlrC : lrCount x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n := rfl
    rw [hlrC, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hnpos)]
    ring
  have hJ2nn : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
        / (x * lrA x) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one hx)
    apply div_nonneg _ (mul_nonneg hxpos.le hApos.le)
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    have hnx : (n:ℝ) ≤ x := by
      have h1 : n ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hn).2
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have hlog : 0 ≤ Real.log (x/(n:ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hnpos]
      simpa using hnx
    exact mul_nonneg (lrH_nonneg n) hlog
  have hJ2le : ∀ᶠ x : ℝ in Filter.atTop,
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
        / (x * lrA x) ≤ 1 / lrA x := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one hx)
    have hxA : (0:ℝ) < x * lrA x := mul_pos hxpos hApos
    have hJle : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ))) ≤ x := by
      calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ))
          ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log (x/(n:ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
            have hnpos : (0:ℝ) < (n:ℝ) := by
              exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
            have hnx : (n:ℝ) ≤ x := by
              have h1 : n ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hn).2
              exact le_trans (by exact_mod_cast h1)
                (Nat.floor_le (by linarith))
            have hlog : 0 ≤ Real.log (x/(n:ℝ)) := by
              apply Real.log_nonneg
              rw [le_div_iff₀ hnpos]
              simpa using hnx
            calc lrH n * Real.log (x/(n:ℝ))
                ≤ 1 * Real.log (x/(n:ℝ)) :=
                  mul_le_mul_of_nonneg_right (lrH_le_one n) hlog
              _ = Real.log (x/(n:ℝ)) := one_mul _
        _ ≤ x := lr_log_sum_le hx
    calc (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ))) / (x * lrA x)
        ≤ x / (x * lrA x) :=
          div_le_div_of_nonneg_right hJle hxA.le
      _ = 1 / lrA x := by
          have hxne : x ≠ 0 := ne_of_gt hxpos
          have hAne : lrA x ≠ 0 := ne_of_gt hApos
          field_simp
  have h1A : Filter.Tendsto (fun x => 1 / lrA x) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp hAinf
    refine h.congr' ?_
    filter_upwards with x
    exact (one_div _).symm
  have hJ2 : Filter.Tendsto
      (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
        / (x * lrA x))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1A
      hJ2nn hJ2le
  have hHlog : Filter.Tendsto
      (fun x => lrCount x * Real.log x / (x * lrA x))
      Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun x => lrCount x * Real.log x / (x * lrA x)) =ᶠ[Filter.atTop]
        (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
          / (x * lrA x)
          + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) / (x * lrA x)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with x hx
      rw [hJ2eq x hx]
      ring
    have hsum := hJ2.add lr_L_tendsto
    rw [show (0:ℝ) + 1/2 = 1/2 by ring] at hsum
    have hsum' : Filter.Tendsto
        (fun x => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (x/(n:ℝ)))
          / (x * lrA x)
          + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, lrH n * Real.log (n:ℝ)) / (x * lrA x))
        Filter.atTop (nhds (1/2)) := hsum
    exact hsum'.congr' heq.symm
  have heq2 : (fun x => (lrCount x * Real.log x / (x * lrA x))
        * (lrA x / Real.sqrt (Real.log x)))
      =ᶠ[Filter.atTop]
      (fun x => lrCount x * Real.sqrt (Real.log x) / x) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hsq : Real.sqrt (Real.log x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog)
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one (le_of_lt hx))
    have hxne : x ≠ 0 := ne_of_gt (by linarith)
    have hAne : lrA x ≠ 0 := ne_of_gt hApos
    have hdiv : Real.log x / Real.sqrt (Real.log x)
        = Real.sqrt (Real.log x) := by
      rw [div_eq_iff hsq, Real.mul_self_sqrt hlog.le]
    calc (lrCount x * Real.log x / (x * lrA x))
            * (lrA x / Real.sqrt (Real.log x))
        = (lrCount x / x) * (Real.log x / Real.sqrt (Real.log x)) := by
          field_simp
      _ = (lrCount x / x) * Real.sqrt (Real.log x) := by rw [hdiv]
      _ = lrCount x * Real.sqrt (Real.log x) / x := by ring
  have hprod := hHlog.mul hA
  have eα : (1/2 : ℝ) * α = α / 2 := by ring
  rw [eα] at hprod
  have hprod' : Filter.Tendsto
      (fun x => (lrCount x * Real.log x / (x * lrA x))
        * (lrA x / Real.sqrt (Real.log x)))
      Filter.atTop (nhds (α/2)) := hprod
  exact hprod'.congr' heq2

/-- `lrCount` vanishes below `1`. -/
lemma lrCount_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) : lrCount y = 0 := by
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  simp [lrCount, hfl]

/-- The square-root log ratio `√(log x) / √(log (x / c))` tends to `1`. -/
lemma lr_sqrt_ratio_tendsto (c : ℝ) (hc : 1 ≤ c) :
    Filter.Tendsto
      (fun x : ℝ => Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c)))
      Filter.atTop (nhds 1) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hx : Filter.Tendsto (fun x : ℝ => x / c) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hc0 tendsto_id
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log c / Real.log x)
      Filter.atTop (nhds 0) := by
    have hloginv : Filter.Tendsto (fun x : ℝ => (Real.log x)⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have h := Filter.Tendsto.const_mul (Real.log c) hloginv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with x
    rw [div_eq_mul_inv]
  have hratio : Filter.Tendsto (fun x : ℝ => Real.log (x / c) / Real.log x)
      Filter.atTop (nhds 1) := by
    have heq : (fun x : ℝ => Real.log (x / c) / Real.log x) =ᶠ[Filter.atTop]
        (fun x : ℝ => 1 - Real.log c / Real.log x) := by
      filter_upwards [Filter.eventually_gt_atTop 1] with x hx1
      have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
      rw [Real.log_div (ne_of_gt hxpos) (ne_of_gt hc0),
        sub_div, div_self hlogx]
    have h1 : Filter.Tendsto (fun x : ℝ => 1 - Real.log c / Real.log x)
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    exact h1.congr' heq.symm
  have hsqrt : Filter.Tendsto
      (fun x : ℝ => Real.sqrt (Real.log (x / c) / Real.log x))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at h
    exact h
  have hinv : Filter.Tendsto
      (fun x : ℝ => (Real.sqrt (Real.log (x / c) / Real.log x))⁻¹)
      Filter.atTop (nhds 1) := by
    have h := Filter.Tendsto.inv₀ hsqrt one_ne_zero
    rwa [inv_one] at h
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have hlogy : (0 : ℝ) < Real.log (x / c) := Real.log_pos hy1
  rw [Real.sqrt_div hlogy.le, inv_div]

/-- Pointwise limit of the `k`-th summand in the `B`-sum. -/
lemma lr_f_tendsto (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hH : Filter.Tendsto
      (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    Filter.Tendsto
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  set c : ℝ := (k : ℝ) ^ 2 with hc
  have hcc : (0 : ℝ) < c := pow_pos hkpos 2
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
  have h1 : Filter.Tendsto
      (fun x : ℝ => lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c))
      Filter.atTop (nhds (α / 2)) :=
    hH.comp (Filter.Tendsto.atTop_div_const hcc tendsto_id)
  have h2 := lr_sqrt_ratio_tendsto c hc1
  have hmul : Filter.Tendsto
      (fun x : ℝ => (lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c)) *
        (Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c))))
      Filter.atTop (nhds ((α / 2) * 1)) :=
    h1.mul h2
  rw [mul_one] at hmul
  have hscale : Filter.Tendsto
      (fun x : ℝ => (lrG k / c) *
        ((lrCount (x / c) * Real.sqrt (Real.log (x / c)) / (x / c)) *
        (Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / c)))))
      Filter.atTop (nhds ((lrG k / c) * (α / 2))) :=
    Filter.Tendsto.const_mul _ hmul
  have e : (lrG k / c) * (α / 2) = lrG k * (α / 2) / c := by ring
  rw [e] at hscale
  refine hscale.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < x / c := div_pos hxpos hcc
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hcc]
    linarith
  have hlogy : (0 : ℝ) < Real.log (x / c) := Real.log_pos hy1
  have hs2 : Real.sqrt (Real.log (x / c)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hlogy)
  have hyc : (x / c) ≠ 0 := ne_of_gt hypos
  have hxc0 : x ≠ 0 := ne_of_gt hxpos
  have hc0n : c ≠ 0 := ne_of_gt hcc
  field_simp

/-- Uniform bound for `lrCount y · √(log y) / y` over `y ≥ 2`. -/
lemma lr_count_uniform_bound (α : ℝ) (hα : 0 < α)
    (hH : Filter.Tendsto
      (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    ∃ D : ℝ, 0 < D ∧
      ∀ y : ℝ, 2 ≤ y → lrCount y * Real.sqrt (Real.log y) / y ≤ D := by
  have h1 : ∀ᶠ y : ℝ in Filter.atTop,
      lrCount y * Real.sqrt (Real.log y) / y < α / 2 + 1 :=
    hH.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at h1
  obtain ⟨Y₁, hY₁⟩ := h1
  set Y₀ : ℝ := max Y₁ 2 with hY₀
  have hY₀ge : (2 : ℝ) ≤ Y₀ := le_max_right _ _
  refine ⟨max (α / 2 + 1) (Real.sqrt (Real.log Y₀)),
    lt_max_of_lt_left (show (0 : ℝ) < α / 2 + 1 by linarith),
    fun y hy => ?_⟩
  rcases le_total y Y₀ with hle | hle
  · have hypos : (0 : ℝ) < y := by linarith
    have hYpos : (0 : ℝ) < Y₀ := by linarith
    have hlog_le : Real.log y ≤ Real.log Y₀ :=
      Real.log_le_log hypos hle
    have hsq_le : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log Y₀) :=
      Real.sqrt_le_sqrt hlog_le
    have h1 : lrCount y * Real.sqrt (Real.log y)
        ≤ Real.sqrt (Real.log Y₀) * y := by
      calc lrCount y * Real.sqrt (Real.log y)
          ≤ y * Real.sqrt (Real.log y) :=
            mul_le_mul_of_nonneg_right (lrCount_le hypos.le)
              (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (Real.log Y₀) * y := by
            calc y * Real.sqrt (Real.log y)
                ≤ y * Real.sqrt (Real.log Y₀) :=
                  mul_le_mul_of_nonneg_left hsq_le hypos.le
              _ = Real.sqrt (Real.log Y₀) * y := mul_comm _ _
    have h2 : lrCount y * Real.sqrt (Real.log y) / y
        ≤ Real.sqrt (Real.log Y₀) := by
      rw [div_le_iff₀ hypos]
      linarith [h1]
    exact le_trans h2 (le_max_right _ _)
  · have hY₁le : Y₁ ≤ y := le_trans (le_max_left _ _) hle
    have hlt := hY₁ y hY₁le
    have hle2 : lrCount y * Real.sqrt (Real.log y) / y ≤ α / 2 + 1 := le_of_lt hlt
    exact le_trans hle2 (le_max_left _ _)

/-- Dominating bound for the `k`-th summand in the `B`-sum. -/
noncomputable def lrBnd (D : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt 2 * D + 2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2

/-- The dominating bound is summable. -/
lemma lr_bnd_summable (D : ℝ) : Summable (lrBnd D) := by
  have h1 : Summable (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2) := by
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have he : (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2)
        = (fun k : ℕ => (Real.sqrt 2 * D) * ((1 : ℝ) / (k : ℝ) ^ 2)) := by
      funext k
      ring
    rw [he]
    exact hs.mul_left _
  have h2 : Summable
      (fun k : ℕ => (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) := by
    have hs : Summable
        (fun k : ℕ => (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)) :=
      ((Real.summable_nat_rpow_inv (p := (3 / 2 : ℝ))).mpr
        (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
    · apply div_nonneg _ (sq_nonneg _)
      apply mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · have hkpos : (0 : ℝ) < (k : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hK : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
        have hR : (0 : ℝ) < (k : ℝ) ^ ((3 / 2 : ℝ)) :=
          Real.rpow_pos_of_pos hkpos _
        have hsqrt_le : Real.sqrt (Real.log k) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (Real.log_le_self hkpos.le)
        have hkey : Real.sqrt (Real.log k) * (k : ℝ) ^ ((3 / 2 : ℝ))
            ≤ (k : ℝ) ^ 2 := by
          have hle := mul_le_mul_of_nonneg_right hsqrt_le hR.le
          have eR : Real.sqrt (k : ℝ) * (k : ℝ) ^ ((3 / 2 : ℝ))
              = (k : ℝ) ^ 2 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hkpos]
            norm_num [Real.rpow_two]
          rwa [eR] at hle
        have eR2 : (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)
            = 2 / (k : ℝ) ^ ((3 / 2 : ℝ)) :=
          (div_eq_mul_inv _ _).symm
        rw [eR2, div_le_div_iff₀ hK hR]
        have h2x := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ 2 by norm_num)
        linarith [h2x]
  have hsum : Summable (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2 +
      (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) := h1.add h2
  have heq : (fun k : ℕ => (Real.sqrt 2 * D) / (k : ℝ) ^ 2 +
      (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2) = lrBnd D := by
    funext k
    unfold lrBnd
    rw [add_div]
  rw [← heq]
  exact hsum

/-- Domination of the `B`-summands by the summable bound. -/
lemma lr_B_dominated (D : ℝ)
    (hDb : ∀ y : ℝ, 2 ≤ y → lrCount y * Real.sqrt (Real.log y) / y ≤ D) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x‖
        ≤ lrBnd D k := by
  have hDnn : (0 : ℝ) ≤ D := by
    have h2 := hDb 2 le_rfl
    have hnn : (0 : ℝ) ≤ lrCount 2 * Real.sqrt (Real.log 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (lrCount_nonneg _) (Real.sqrt_nonneg _)
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16] with x hx
  intro k
  rcases eq_or_ne k 0 with rfl | hk0
  · have hb0 : lrBnd D 0 = 0 := by
      unfold lrBnd
      norm_num
    rw [lrG_zero, hb0]
    simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
    have hxpos : (0 : ℝ) < x := by linarith
    have hnn : (0 : ℝ)
        ≤ lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x := by
      apply div_nonneg _ hxpos.le
      apply mul_nonneg _ (Real.sqrt_nonneg _)
      exact mul_nonneg (lrG_nonneg k) (lrCount_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hlogk_nn : (0 : ℝ) ≤ Real.log k := Real.log_nonneg hkR
    have hb_extra : (0 : ℝ) ≤ 2 * Real.sqrt (Real.log k) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hb_main : (0 : ℝ) ≤ Real.sqrt 2 * D :=
      mul_nonneg (Real.sqrt_nonneg _) hDnn
    by_cases hcase : (k : ℝ) ^ 2 ≤ Real.sqrt x
    · have hsqrt4 : (4 : ℝ) ≤ Real.sqrt x := by
        have h16 : Real.sqrt 16 ≤ Real.sqrt x :=
          Real.sqrt_le_sqrt (by linarith)
        have e16 : Real.sqrt (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rwa [e16] at h16
      have hsqrtx_nn : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
      have hy_ge : Real.sqrt x ≤ x / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ hc0]
        calc Real.sqrt x * (k : ℝ) ^ 2
            ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hcase hsqrtx_nn
          _ = x := Real.mul_self_sqrt (by linarith)
      have hy2 : (2 : ℝ) ≤ x / (k : ℝ) ^ 2 := by linarith
      have hypos : (0 : ℝ) < x / (k : ℝ) ^ 2 := by linarith
      have hD := hDb _ hy2
      have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
      have hlogc : Real.log ((k : ℝ) ^ 2) ≤ (1 / 2) * Real.log x := by
        have h1 : Real.log ((k : ℝ) ^ 2) ≤ Real.log (Real.sqrt x) :=
          Real.log_le_log (pow_pos hkpos 2) hcase
        have h2 : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
          rw [Real.log_sqrt (by linarith)]
          ring
        linarith
      have hlogy : Real.log (x / (k : ℝ) ^ 2)
          = Real.log x - Real.log ((k : ℝ) ^ 2) :=
        Real.log_div (ne_of_gt hxpos) (ne_of_gt hc0)
      have hlogy_ge : (1 / 2) * Real.log x ≤ Real.log (x / (k : ℝ) ^ 2) := by
        linarith
      have hlogy_pos : (0 : ℝ) < Real.log (x / (k : ℝ) ^ 2) := by linarith
      have hratio : Real.sqrt (Real.log x)
          / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) ≤ Real.sqrt 2 := by
        have h1 : Real.log x / Real.log (x / (k : ℝ) ^ 2) ≤ 2 := by
          rw [div_le_iff₀ hlogy_pos]
          linarith
        calc Real.sqrt (Real.log x) / Real.sqrt (Real.log (x / (k : ℝ) ^ 2))
            = Real.sqrt (Real.log x / Real.log (x / (k : ℝ) ^ 2)) := by
              rw [Real.sqrt_div hlogx_pos.le]
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
      have hHle : lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) := by
        have hspos : (0 : ℝ) < Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) :=
          Real.sqrt_pos.mpr hlogy_pos
        have hD' : lrCount (x / (k : ℝ) ^ 2)
              * Real.sqrt (Real.log (x / (k : ℝ) ^ 2))
            ≤ D * (x / (k : ℝ) ^ 2) :=
          (div_le_iff₀ hypos).mp hD
        rw [le_div_iff₀ hspos]
        exact hD'
      have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) := by
        calc lrG k * lrCount (x / (k : ℝ) ^ 2)
            ≤ 1 * lrCount (x / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (lrG_le_one k) (lrCount_nonneg _)
          _ = lrCount (x / (k : ℝ) ^ 2) := one_mul _
          _ ≤ _ := hHle
      have hspos : (0 : ℝ) < Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) :=
        Real.sqrt_pos.mpr hlogy_pos
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      have hs2n : Real.sqrt (Real.log (x / (k : ℝ) ^ 2)) ≠ 0 := ne_of_gt hspos
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x
          ≤ (D * (x / (k : ℝ) ^ 2)
              / Real.sqrt (Real.log (x / (k : ℝ) ^ 2)))
              * Real.sqrt (Real.log x) / x := by
              apply div_le_div_of_nonneg_right _ hxpos.le
              exact mul_le_mul_of_nonneg_right g1 (Real.sqrt_nonneg _)
        _ = D * (Real.sqrt (Real.log x)
            / Real.sqrt (Real.log (x / (k : ℝ) ^ 2))) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ D * Real.sqrt 2 / (k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hc0.le
              exact mul_le_mul_of_nonneg_left hratio hDnn
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [mul_comm D (Real.sqrt 2)]
    · have hlt : Real.sqrt x < (k : ℝ) ^ 2 := lt_of_not_ge hcase
      have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
      have hlog_lt : Real.log x < 4 * Real.log k := by
        have h1 : Real.log (Real.sqrt x) < Real.log ((k : ℝ) ^ 2) :=
          Real.log_lt_log (Real.sqrt_pos.mpr (by linarith)) hlt
        have h2 : Real.log (Real.sqrt x) = Real.log x / 2 :=
          Real.log_sqrt (by linarith)
        have h3 : Real.log ((k : ℝ) ^ 2) = 2 * Real.log (k : ℝ) := by
          rw [Real.log_pow]
          norm_num
        linarith
      have hy_nn : (0 : ℝ) ≤ x / (k : ℝ) ^ 2 := div_nonneg hxpos.le hc0.le
      have hHle : lrCount (x / (k : ℝ) ^ 2) ≤ x / (k : ℝ) ^ 2 :=
        lrCount_le hy_nn
      have hsq_le : Real.sqrt (Real.log x)
          ≤ 2 * Real.sqrt (Real.log k) := by
        have h1 : Real.log x ≤ 4 * Real.log k := le_of_lt hlog_lt
        calc Real.sqrt (Real.log x)
            ≤ Real.sqrt (4 * Real.log k) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (Real.log k) := by
              have e4 : Real.sqrt (4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
              rw [Real.sqrt_mul (by norm_num), e4]
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x
          ≤ 1 * (x / (k : ℝ) ^ 2) * (2 * Real.sqrt (Real.log k)) / x := by
            apply div_le_div_of_nonneg_right _ hxpos.le
            have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
                ≤ 1 * (x / (k : ℝ) ^ 2) := by
              calc lrG k * lrCount (x / (k : ℝ) ^ 2)
                  ≤ 1 * lrCount (x / (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_right (lrG_le_one k) (lrCount_nonneg _)
                _ ≤ 1 * (x / (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hHle (by norm_num)
            exact mul_le_mul g1 hsq_le (Real.sqrt_nonneg _)
              (by simpa using hy_nn)
        _ = (2 * Real.sqrt (Real.log k)) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [hb_main]

/-- `B(x) · √(log x) / x` as a topological sum over `k`. -/
lemma lr_B_tsum (x : ℝ) :
    lrB x * Real.sqrt (Real.log x) / x
      = ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x := by
  have hvan : ∀ k : ℕ, k ∉ Finset.Ioc 0 ⌊x⌋₊ →
      lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x = 0 := by
    intro k hk
    rw [Finset.mem_Ioc, not_and] at hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [lrG_zero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1pos : 0 < k := hk1
      have hkN : ⌊x⌋₊ < k := lt_of_not_ge (hk hk1pos)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1pos
      have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
      have hkk : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
        have h : ⌊x⌋₊ + 1 ≤ k := by omega
        calc (⌊x⌋₊ : ℝ) + 1 = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one]
          _ ≤ (k : ℝ) := by exact_mod_cast h
      have hkx : x < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) hkk
      have hkk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr h1k)]
      have hlt : x / (k : ℝ) ^ 2 < 1 := by
        rw [div_lt_one hc0]
        exact lt_of_lt_of_le hkx hkk2
      have h0 : lrCount (x / (k : ℝ) ^ 2) = 0 := lrCount_eq_zero_of_lt_one hlt
      simp [h0]
  have e : (∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
      * Real.sqrt (Real.log x) / x)
      = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x :=
    tsum_eq_sum hvan
  rw [e]
  unfold lrB
  rw [Finset.sum_mul, Finset.sum_div]

/-- Summability of `lrG k / k ^ 2`. -/
lemma lr_G_div_sq_summable :
    Summable (fun k : ℕ => lrG k / (k : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  · apply div_nonneg (lrG_nonneg k)
    positivity
  · apply div_le_div_of_nonneg_right (lrG_le_one k) (by positivity)

/-- The `G`-series has positive sum. -/
lemma lr_G_div_sq_tsum_pos :
    0 < ∑' k : ℕ, lrG k / (k : ℝ) ^ 2 := by
  refine Summable.tsum_pos lr_G_div_sq_summable (fun k => ?_) 1 ?_
  · apply div_nonneg (lrG_nonneg k)
    positivity
  · rw [lrG_one]
    norm_num

/-- Dominated convergence for the `k`-sum: `B(x) · √(log x) / x → c₀ > 0`. -/
lemma lr_B_tendsto (α : ℝ) (hα : 0 < α)
    (hH : Filter.Tendsto (fun x => lrCount x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (α / 2))) :
    Filter.Tendsto (fun x => lrB x * Real.sqrt (Real.log x) / x)
        Filter.atTop (nhds ((α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2))) := by
  obtain ⟨D, hDpos, hDb⟩ := lr_count_uniform_bound α hα hH
  have hBsum := lr_bnd_summable D
  have hpt : ∀ k : ℕ, Filter.Tendsto
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [lrG_zero, zero_mul, zero_div]
      exact tendsto_const_nhds
    · exact lr_f_tendsto k (Nat.one_le_iff_ne_zero.mpr hk0) α hH
  have hdom : ∀ᶠ x : ℝ in Filter.atTop, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * Real.sqrt (Real.log x) / x‖
        ≤ lrBnd D k :=
    lr_B_dominated D hDb
  have hlim := tendsto_tsum_of_dominated_convergence hBsum hpt hdom
  have heq : (fun x : ℝ => ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * Real.sqrt (Real.log x) / x)
      =ᶠ[Filter.atTop] (fun x => lrB x * Real.sqrt (Real.log x) / x) := by
    filter_upwards [Filter.eventually_ge_atTop 0] with x _
    exact (lr_B_tsum x).symm
  have hlimB : Filter.Tendsto (fun x => lrB x * Real.sqrt (Real.log x) / x)
      Filter.atTop (nhds (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)) :=
    hlim.congr' heq
  have hS := lr_G_div_sq_tsum_pos
  have htsum_eq : (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)
      = (α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2) := by
    have e : ∀ k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2
        = (α / 2) * (lrG k / (k : ℝ) ^ 2) := fun k => by ring
    simp_rw [e]
    exact tsum_mul_left
  rw [← htsum_eq]
  exact hlimB

lemma lrB_eq_card (n : ℕ) [DecidablePred (fun m : ℕ => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)] :
    (((Finset.Icc 1 n).filter (fun m : ℕ => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)).card : ℝ) = lrB n := by
  rw [← lr_twoSq_count_eq (Nat.cast_nonneg n)]
  congr 2
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩

lemma landau_ratio : Tendsto (fun n : ℕ => lrB n / (landauK * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))))
    atTop (𝓝 1) := by
  have hC := zeroCutoffConstant_pos
  have hB := lr_B_tendsto (2 * zeroCutoffConstant) (by positivity)
    (lr_count_tendsto _ lrA_limit)
  rw [lrG_tsum_eq, landauK_eq] at hB
  have h := (hB.div_const landauK).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [div_self landauK_pos.ne'] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem main :
    ∃ K : ℝ,
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 K) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun m : ℕ => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)).card : ℝ))
      (fun n : ℕ => K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  refine ⟨landauK, tendsto_landauK, ?_⟩
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine landau_ratio.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [lrB_eq_card n]

end

end LandauK242433

theorem OMA.solution : OMA.R_oeis_a242433_R2.H2 :=
  LandauK242433.main
