import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R2

open ComplexityTheory

def H1 : Prop :=
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V →
    ∀ N : ℕ, ∃ x : List Bool, N ≤ x.length ∧
      ¬ ((∀ w : List Bool, w.length = x.length + 1 → R (x, w) = false) ↔
         (∃ u : List Bool, u.length ≤ p.eval x.length ∧ V (x, u) = true))

def H2 : Prop :=
  ∀ (R0 : List Bool × List Bool → Bool),
    (∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V →
      ∀ N : ℕ, ∃ x : List Bool, N ≤ x.length ∧
        ¬ ((∀ w : List Bool, w.length = x.length + 1 → R0 (x, w) = false) ↔
           (∃ u : List Bool, u.length ≤ p.eval x.length ∧ V (x, u) = true))) →
    ¬ ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      ∀ x : List Bool,
        (∀ w : List Bool, w.length = x.length + 1 → R0 (x, w) = false) ↔
        (∃ u : List Bool, u.length ≤ p.eval x.length ∧ V (x, u) = true)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3.H1 := by
  intro h1 h2
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1+1,p.2)) else some (0,rest))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: rest => (unary rest).map (fun a => ((p,a.1),a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun bits => do
    let (a,rest) ← lit bits
    let (b,rest) ← lit rest
    let (c,rest) ← lit rest
    some ((a,b,c),rest)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun bits => if bits.isEmpty then some [] else none)
      (fun _ previous bits => if bits.isEmpty then some [] else do
        let (c,rest) ← clause bits
        let cs ← previous rest
        some (c::cs))
  let R := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length+1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let value := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        cs.all (fun c => decide (c.1.2 < p.1.length+1) &&
          decide (c.2.1.2 < p.1.length+1) && decide (c.2.2.2 < p.1.length+1)) &&
          cs.all (fun c => value c.1 || value c.2.1 || value c.2.2)
  exact h2 R h1

end OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R2
