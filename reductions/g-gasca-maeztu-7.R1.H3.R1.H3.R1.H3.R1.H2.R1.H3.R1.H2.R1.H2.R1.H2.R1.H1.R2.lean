import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Classify marked traces by their occurrence in the five rows. -/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) →
  let d := q \ (R.erase q).biUnion id
  let O := X \ R.biUnion id
  let M := fun (K : Finset (ℝ × ℝ)) => (∃ t, line t ∧ K = t \ l) ∧ (O ∩ K).card = 3 ∧ ¬Disjoint K d
  let I := fun K => M K ∧ ∀ i ∈ d, ∀ t ∈ S i, K ≠ t \ l
  (∃ K J, I K ∧ I J ∧ K ≠ J) → False

def H2 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) →
  let d := q \ (R.erase q).biUnion id
  let O := X \ R.biUnion id
  let M := fun (K : Finset (ℝ × ℝ)) => (∃ t, line t ∧ K = t \ l) ∧ (O ∩ K).card = 3 ∧ ¬Disjoint K d
  let I := fun K => M K ∧ ∀ i ∈ d, ∀ t ∈ S i, K ≠ t \ l
  (∃ K, I K ∧ ∀ J, M J → J = K) → False

def H3 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) →
  let d := q \ (R.erase q).biUnion id
  let O := X \ R.biUnion id
  let M := fun (K : Finset (ℝ × ℝ)) => (∃ t, line t ∧ K = t \ l) ∧ (O ∩ K).card = 3 ∧ ¬Disjoint K d
  let I := fun K => M K ∧ ∀ i ∈ d, ∀ t ∈ S i, K ≠ t \ l
  (∀ K J, I K → I J → K = J) →
  (∀ K, I K → ∃ J, M J ∧ J ≠ K) → False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 X Z gc hit line cov cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other

  let d := q \ (R.erase q).biUnion id
  let O := X \ R.biUnion id
  let M := fun (K : Finset (ℝ × ℝ)) => (∃ t, line t ∧ K = t \ l) ∧ (O ∩ K).card = 3 ∧ ¬Disjoint K d
  let I := fun K => M K ∧ ∀ i ∈ d, ∀ t ∈ S i, K ≠ t \ l
  by_cases pair : (∃ K J, I K ∧ I J ∧ K ≠ J)
  · exact h1 X Z gc cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other pair
  by_cases single : (∃ K, I K ∧ ∀ J, M J → J = K)
  · exact h2 X Z gc cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other single
  refine h3 X Z gc cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other ?_ ?_
  · intro K J hk hj
    exact Classical.byContradiction fun ne => pair ⟨K,J,hk,hj,ne⟩
  · intro K hk
    by_contra none
    exact single ⟨K,hk,fun J hj => Classical.byContradiction fun ne => none ⟨J,hj,ne⟩⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
