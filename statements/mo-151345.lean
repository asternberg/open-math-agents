import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A homology obstruction for an infinitesimal multiplicative action
Source: https://mathoverflow.net/questions/151345
Credit: @asternberg

On a smooth quasi-projective variety use V = Γ(X,𝒪) and let D be the
derivation on global functions induced by the vector field. Evaluation
at complex points separates these functions. The action is parameterized
by exp(t) at the identity. This test needs only its point action and
the derivatives of the scalar observables, so applies to any algebraic
action independently of the choice of compactification.

The two-term complex computing Lie algebra homology with character twist
λ has differential D−λ. Its first homology is the kernel, its zeroth
homology is the quotient by the image. The natural map from first to
zeroth homology is injective for every λ, and the first group is zero
unless λ is integral. This is a necessary condition. It excludes the
translation vector field on the affine line, where the class of 1 dies.
It need not detect vector fields on varieties with only constant functions.
-/

namespace OMA.S_mo_151345
open Polynomial
noncomputable section

def mult (t : ℂ) := Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def boundary (D : V →ₗ[ℂ] V) (μ : ℂ) := D - μ • LinearMap.id

def generates {X : Type} [MulAction ℂˣ X] (ev : X → V →ₗ[ℂ] ℂ)
    (D : V →ₗ[ℂ] V) : Prop :=
  ∀ x f, HasDerivAt (fun t => ev (mult t • x) f) (ev x (D f)) 0

theorem main :
    (∀ (X V : Type) [MulAction ℂˣ X] [AddCommGroup V] [Module ℂ V]
      (ev : X → V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V),
      (∀ f, (∀ x, ev x f=0) → f=0) → generates ev D →
      ∀ μ : ℂ, Disjoint (LinearMap.ker (boundary D μ)) (LinearMap.range (boundary D μ)) ∧
        ((∀ n : ℤ, μ ≠ (n : ℂ)) → LinearMap.ker (boundary D μ) = ⊥)) ∧
    (1 : ℂ[X]) ∈ LinearMap.ker (boundary derivative 0) ⊓ LinearMap.range (boundary derivative 0) ∧
    ¬ ∃ A : MulAction ℂˣ ℂ, @generates ℂ[X] _ _ ℂ A (fun x : ℂ => (aeval x).toLinearMap) derivative := by
  sorry

end
end OMA.S_mo_151345
