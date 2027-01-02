import OMAStatements.S_mo_379006_c2

theorem OMA.solution : type_of% @OMA.S_mo_379006_c2.main := by
  intro A ha hm
  let a := A 0 0
  let m := a * A 1 1 - A 0 1 * A 1 0
  have ha' : a ≠ 0 := ha
  have hm' : m ≠ 0 := hm
  let p := (a * A 2 1 - A 2 0 * A 0 1) / m
  let q := (a * A 1 2 - A 1 0 * A 0 2) / m
  let r := A 2 2 - (A 2 0 / a) * a * (A 0 2 / a) - p * (m / a) * q
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, 0, 0; A 1 0 / a, 1, 0; A 2 0 / a, p, 1]
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a, 0, 0; 0, m / a, 0; 0, 0, r]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, A 0 1 / a, A 0 2 / a; 0, 1, q; 0, 0, 1]
  refine ⟨L, D, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, L, D, U]
    all_goals
      first
      | rfl
      | dsimp only [r]; ring
      | (try dsimp only [p, q]); field_simp [ha', hm'] <;> (try dsimp only [m, a]) <;> ring
