import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

/-!
# Almost every thread in the inverse limit of classical Laver tables has bounded periods

Source: Joseph Van Name, MathOverflow 257921, https://mathoverflow.net/questions/257921
Credit: @asternberg
The table conventions follow the formalization of MO 226489 by @romechenko.
Source: https://github.com/lefttosolve2/open-math-agents/pull/116629

We use the algebraic definition of the event E in the final note of the question.
At level n the labels run from 1 through 2^n, with the top label representing
zero modulo 2^n. Projection is reduction of the label, with this same convention.
At n = 0 there is a single label. The law is specified by its uniform finite
marginals on compatible threads. These cylinders generate the Borel sigma
algebra of the inverse limit, here inherited from the product of discrete spaces.

The test in U m needs only n > m. At n ≤ m the right argument represents
the top label, which is right absorbing. A thread passes every test exactly
when its finite row periods are unbounded. The question asks for the measure
of that set, even though under the stated large-cardinal assumption it is dense.
-/

namespace OMA.S_mo_257921

open MeasureTheory
open scoped ENNReal

def InTable (n x : ℕ) : Prop := 1 ≤ x ∧ x ≤ 2 ^ n

/-- Classical Laver operations, restricted to their finite carriers. -/
def IsLaverFamily (op : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ,
    (∀ x y, InTable n x → InTable n y → InTable n (op n x y)) ∧
    (∀ x, InTable n x → op n x 1 = if x = 2 ^ n then 1 else x + 1) ∧
    (∀ x y z, InTable n x → InTable n y → InTable n z →
      op n x (op n y z) = op n (op n x y) (op n x z))

/-- A point of the inverse limit. -/
abbrev Thread := {x : ℕ → ℕ // (∀ n, InTable n (x n)) ∧
  ∀ m n, m ≤ n → x n % 2 ^ m = x m % 2 ^ m}

/-- The m-th open test in the question. -/
def U (op : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Set Thread :=
  {x | ∃ n : ℕ, m < n ∧ op n (x.val n) (2 ^ m) < 2 ^ n}

theorem main :
    ∀ (op : ℕ → ℕ → ℕ → ℕ), IsLaverFamily op →
      ∀ (μ : Measure Thread), IsProbabilityMeasure μ →
        (∀ n i : ℕ, InTable n i → μ {x : Thread | x.val n = i} = (1 / 2 : ℝ≥0∞) ^ n) →
          μ (⋂ m : ℕ, U op m) = 0 := by
  sorry

end OMA.S_mo_257921
