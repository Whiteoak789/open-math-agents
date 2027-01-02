-- corrects: mo-324454
import Mathlib

/-!
# Critical-point chains in permutative self-distributive algebras

Source: <https://mathoverflow.net/questions/324454> (Joseph Van Name, 2019).
The question asks:

> "Suppose that $n$ is a natural number. Then does there exist a permutative algebra $(X,*,1)$ along with some $x,y\in X$ where $$\mathrm{crit}(x*y)<\mathrm{crit}(x^{[2]}*y)<\dots<\mathrm{crit}(x^{[n]}*y)?$$"

It asks whether, for each natural number `n`, there is a permutative
algebra `(X, *, 1)` and `x, y : X` with
`crit(x*y) < crit(x^[2]*y) < ... < crit(x^[n]*y)`, and what happens if `X` is finite.

## Original mismatch

The original `statements/mo-324454.lean` only stated `x^[n+1] = x^[n] * x^[n]` and
the comment's remark that a nontrivial permutative algebra is not associative. Its
docstring states that the main critical-point chain question is not stated. It had
no `crit` preorder or strict comparison and no existential chain question; right
powers occurred only through the shifted recursive sequence `p`, with
`p n = x^[n+1]`.

## Corrected interpretation

Per the maintainer decision, this states only the unrestricted question: for every
`n >= 1` there are `(X, *, 1)` and `x, y` with the chain; the algebra and witnesses
may depend on `n`, and `X` need not be finite.

The source identities are left self-distributivity `x*(y*z) = (x*y)*(x*z)`, left
identity `1*x = x`, and right zero `x*1 = 1`; no associativity is assumed. Fibonacci
terms satisfy `t_1 = y`, `t_2 = x`, `t_{n+2} = t_{n+1} * t_n`, and permutative means
every `x, y` has some `n >= 1` with `t_n(x,y) = 1` (the distinguished constant `1`).
The critical preorder is `crit(a) <= crit(b)` iff `a^m * b = 1` for some `m >= 0`,
with `a^0 * b = b`, `a^(m+1) * b = a * (a^m * b)`; this left iteration is distinct
from right powers `x^[1] = x`, `x^[n+1] = x * x^[n]`. Strict comparison is `<=` and
not the reverse. The chain of length `n` has the `n` terms `x^[k] * y` (`1 <= k <= n`)
and its `n - 1` adjacent strict comparisons.

## Finite question and edge cases

The source also asks the same question with finite `X`; that question is omitted here
per the maintainer decision, and finite examples for every `n` would imply this
unrestricted statement by forgetting finiteness. `n = 1` is trivial (one term, no
comparisons; a one-element algebra works). `n = 0` is excluded since `x^[n]` is
defined only for `n >= 1`.
-/

namespace OMA.S_mo_324454_c2
universe u

/-- Left self-distributivity (LD identity). -/
def IsLD {X : Type u} (op : X → X → X) : Prop :=
  ∀ x y z : X, op x (op y z) = op (op x y) (op x z)

/-- Fibonacci terms `fibTerm op x y n` represent the source's `t_{n+1}(x,y)`:
`fibTerm 0 = t_1 = y`, `fibTerm 1 = t_2 = x`, and
`fibTerm (n+2) = fibTerm (n+1) * fibTerm n`. -/
def fibTerm {X : Type u} (op : X → X → X) (x y : X) : ℕ → X
  | 0 => y
  | 1 => x
  | n + 2 => op (fibTerm op x y (n + 1)) (fibTerm op x y n)

/-- An algebra `(X, op, one)` satisfies the three source identities and is
permutative: for all `x, y` some Fibonacci term equals the distinguished `one`. -/
def IsPermutativeAlgebra {X : Type u} (op : X → X → X) (one : X) : Prop :=
  IsLD op ∧
  (∀ x : X, op one x = x) ∧
  (∀ x : X, op x one = one) ∧
  (∀ x y : X, ∃ n : ℕ, fibTerm op x y n = one)

/-- Left iteration `x^m * y`, with `m = 0` giving `y`; kept distinct from right
powers `x^[n]`. -/
def leftIter {X : Type u} (op : X → X → X) (x : X) : ℕ → X → X
  | 0, y => y
  | m + 1, y => op x (leftIter op x m y)

/-- Right powers `x^[n]`, indexed so `rightPow op x 0 = x^[1] = x` and
`rightPow op x (k + 1) = x * rightPow op x k`. -/
def rightPow {X : Type u} (op : X → X → X) (x : X) : ℕ → X
  | 0 => x
  | k + 1 => op x (rightPow op x k)

/-- `critLe op one a b` means `crit(a) <= crit(b)`: some `m >= 0` has
`a^m * b = one`. -/
def critLe {X : Type u} (op : X → X → X) (one a b : X) : Prop :=
  ∃ m : ℕ, leftIter op a m b = one

/-- `critLt op one a b` means `crit(a) < crit(b)`: `crit(a) <= crit(b)` and not
`crit(b) <= crit(a)`. -/
def critLt {X : Type u} (op : X → X → X) (one a b : X) : Prop :=
  critLe op one a b ∧ ¬ critLe op one b a

/-- The `k`-th chain term `x^[k] * y`, for `k >= 1`. -/
def chainTerm {X : Type u} (op : X → X → X) (x y : X) (k : ℕ) : X :=
  op (rightPow op x (k - 1)) y

/-- The strict chain of length `n`: `n` terms `x^[k] * y` (`k = 1, ..., n`) and
`n - 1` adjacent strict comparisons. -/
def Chain {X : Type u} (op : X → X → X) (one x y : X) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n →
    critLt op one (chainTerm op x y k) (chainTerm op x y (k + 1))

/-- For every `n >= 1` there is a permutative algebra and `x, y` with a strict
critical-point chain of length `n` (unrestricted main question only). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ (X : Type) (op : X → X → X) (one : X),
      IsPermutativeAlgebra op one ∧ ∃ x y : X, Chain op one x y n := by
  sorry

end OMA.S_mo_324454_c2
