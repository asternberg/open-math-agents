import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# When is the middle extension locally constant on the whole divisor?
Source https://mathoverflow.net/questions/350805
Credit: @asternberg

Use the unshifted Deligne construction in crossing charts. A punctured
disc with monodromy T has cellular cochains V → V with differential
A = T - 1. At a smooth point truncation leaves ker A in degree zero.

At a node cover the punctured bidisc by the two pieces where respectively
the second and first coordinates are nonzero. Their complexes have
coefficients ker A and ker B and circle differentials B and A. The
overlap is the torus, whose differential in degree zero is (A,B).
We spell out the total Čech differential, then truncate at degree one.
Degree-zero generization to each branch is projection. A locally constant
restriction has no higher stalk cohomology and each branch map is an
isomorphism, with trivial monodromy around the filled point.

This is a local test. Apply it in every crossing chart. No condition
is imposed on monodromy along noncontractible loops of the divisor.
-/
namespace OMA.S_mo_350805
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V
def delta (T : V ≃ₗ[ℂ] V) : Op V := T.toLinearMap - 1
abbrev K (A : Op V) := LinearMap.ker A

def degreeZero (A B : Op V) := {p : K A × K B // (p.1:V) = (p.2:V) ∧
    B p.1 = 0 ∧ A p.2 = 0}

def closedOne (A B : Op V) (u : K A) (v : K B) (w : V) :=
  A w = -(v:V) ∧ B w = (u:V)

def boundary (A B : Op V) (u : K A) (v : K B) (w : V) :=
  ∃ (x : K A) (y : K B), B x = u ∧ A y = v ∧ (x:V) - y = w

def acyclicOne (A B : Op V) :=
  ∀ u v w, closedOne A B u v w → boundary A B u v w

def degreeZeroLocal (A B : Op V) : Prop :=
  Function.Bijective (fun p : degreeZero A B => p.val.1) ∧
  Function.Bijective (fun p : degreeZero A B => p.val.2) ∧
  (∀ x : K A, B x = 0) ∧ (∀ y : K B, A y = 0)

def middleLocal (A B : Op V) := degreeZeroLocal A B ∧ acyclicOne A B

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T U : V ≃ₗ[ℂ] V),
    (∀ x, T (U x) = U (T x)) →
    let A := delta T
    let B := delta U
    (∀ u v w, boundary A B u v w → closedOne A B u v w) ∧
    (degreeZeroLocal A B ↔ K A = K B) ∧
    (acyclicOne A B ↔ K (A * B) = K A ⊔ K B) ∧
    (middleLocal A B ↔ K A = K B ∧ K (A^2) = K A ∧ K (B^2) = K B) := by
  sorry
end
end OMA.S_mo_350805
