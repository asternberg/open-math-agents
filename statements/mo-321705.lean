import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact layers and a stopping test for p-primary points

Question by kdt, https://mathoverflow.net/questions/321705
Credit: @asternberg

Present a ℤₚ-tower by its nested finite fields Fₙ and a lift γ of a
topological generator. On their union the fixed field of γ^(p^n) is Fₙ.
The theorem uses just this property, so it applies to the cyclotomic
tower without any constraint on the reduction of the elliptic curve.

For n ≥ 0 compute Dₙ = E(Fₙ)[pⁿ]. Each such finite computation recovers
the full pⁿ-torsion of the tower, including its completion. Consecutive
equal answers certify the entire group, even at 2. The description and
the test are unconditional. Finiteness for potentially good reduction
in the cyclotomic case is a separate theorem of Imai.
-/

namespace OMA.S_mo_321705
noncomputable section
open WeierstrassCurve
open scoped Classical

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (W : Affine K) (p : ℕ) (F : ℕ → IntermediateField K Ω)

/-- Geometric points in affine coordinates together with the identity. -/
def coordsIn (s : Set Ω) : (W.baseChange Ω).Point → Prop
  | .zero => True
  | .some x y _ => x ∈ s ∧ y ∈ s

def atLayer (n : ℕ) : Set (W.baseChange Ω).Point :=
  {P | coordsIn W (F n) P ∧ p^n • P = 0}

def primary (s : Set Ω) : Set (W.baseChange Ω).Point :=
  {P | coordsIn W s P ∧ ∃ n : ℕ, p^n • P = 0}

def tower : Set Ω := ⋃ n, (F n : Set Ω)

theorem main : ∀ (K Ω : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] [NormedField Ω] [NormedAlgebra K Ω]
    [IsAlgClosed Ω] (W : Affine K) [W.IsElliptic] (p : ℕ), p.Prime →
    ∀ F : ℕ → IntermediateField K Ω, Monotone F → (∀ n, FiniteDimensional K (F n)) →
    ∀ γ : Ω ≃ₐ[K] Ω, (∀ x ∈ tower F, ∀ n : ℕ, (γ^(p^n)) x = x ↔ x ∈ F n) →
    let D := atLayer W p F
    let T := primary W p (closure (tower F))
    T = primary W p (tower F) ∧
    (∀ n : ℕ, (D n).Finite ∧ D n = {P ∈ T | p^n • P = 0}) ∧
    T = ⋃ n, D n ∧
    (∀ n : ℕ, D n = D (n+1) ↔ T = D n) ∧
    (T.Finite ↔ ∃ n : ℕ, D n = D (n+1)) := by
  sorry
end
end OMA.S_mo_321705
