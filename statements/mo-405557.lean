import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Piecewise descent and separation certificates for semialgebraic sets
Source https://mathoverflow.net/questions/405557
Credit: @asternberg

Use a finite polynomial dictionary. Each column is a square times a
product of constraint polynomials. Membership by nonnegative linear
combination is a linear feasibility problem in the weights.
The prescribed patch scores and moves are fixed during the solve.
A different winning move can be used on each patch. No continuity
across a tie or convexity of the set is required.

A positive certificate proves connectedness. A negative one uses two
sample points and excludes the zero slice of a separating polynomial.
Failure of both tests is inconclusive.
-/

namespace OMA.S_mo_405557
noncomputable section
open MvPolynomial
abbrev R (σ : Type) := MvPolynomial σ ℝ
abbrev V (d : ℕ) := Fin d → ℝ

def certified {σ ι : Type} (g : ι → R σ) (p : R σ) : Prop :=
  ∃ n : ℕ, ∃ (b : Fin n → R σ) (s : Fin n → Finset ι) (c : Fin n → ℝ),
    (∀ j, 0 ≤ c j) ∧ p = ∑ j, C (c j) * (b j)^2 * ∏ i ∈ s j, g i

variable {d n m : ℕ}
def feasible (p : Fin n → R (Fin d)) : Set (V d) := {x | ∀ i, 0 ≤ eval x (p i)}

def region (p : Fin n → R (Fin d)) (score : Fin m → R (Fin d)) (j : Fin m) :
    Fin n ⊕ Fin m → R (Fin d)
  | .inl i => p i
  | .inr k => score j - score k

def cylinder (p : Fin n → R (Fin d)) (score : Fin m → R (Fin d)) (j : Fin m) :
    Option (Fin n ⊕ Fin m) → R (Option (Fin d))
  | none => X none * (1-X none)
  | some i => rename some (region p score j i)

def stepTo (F : Fin d → R (Fin d)) (k : Fin d) : R (Option (Fin d)) :=
  (1-X none)*X (some k) + X none*rename some (F k)

def decrease (a : V d) (F : Fin d → R (Fin d)) (k : Fin d) :=
  (∑ i, (X i - C (a i))^2) - C (4*((d:ℝ)+1)) * (F k - C (a k))^2

def positive (p : Fin n → R (Fin d)) (a : V d) (score : Fin m → R (Fin d))
    (F : Fin m → Fin d → R (Fin d)) : Prop :=
  a ∈ feasible p ∧ 0 < m ∧ ∀ j,
    (∀ i, certified (cylinder p score j) (bind₁ (stepTo (F j)) (p i))) ∧
    ∀ k, certified (region p score j) (decrease a (F j) k)

def split (p : Fin n → R (Fin d)) : Prop :=
  ∃ x ∈ feasible p, ∃ y ∈ feasible p, ∃ h q : R (Fin d),
    eval x h < 0 ∧ 0 < eval y h ∧ certified p (-1-q*h)

theorem main :
    (∀ (σ ι : Type) [Finite σ] [Finite ι] (g : ι → R σ) (N : ℕ)
      (b : Fin N → R σ) (s : Fin N → Finset ι),
      ∃ L : (Fin N → ℝ) →ₗ[ℝ] R σ, ∀ c, L c =
        ∑ j, C (c j) * (b j)^2 * ∏ i ∈ s j, g i) ∧
    ∀ (d n : ℕ) (p : Fin n → R (Fin d)),
    (∀ (a : V d) (m : ℕ) (score : Fin m → R (Fin d)) (F : Fin m → Fin d → R (Fin d)),
      positive p a score F → IsConnected (feasible p)) ∧
    (split p → ¬IsPreconnected (feasible p)) := by
  sorry
end
end OMA.S_mo_405557
