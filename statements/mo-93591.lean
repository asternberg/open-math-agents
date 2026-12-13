import Mathlib.Algebra.Algebra.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A fixed transpose involution can obstruct principal polarization

Nicolás, https://mathoverflow.net/questions/93591
Credit: @asternberg

Take the split indefinite quaternion algebra M₂(ℚ) and its maximal
order M₂(ℤ), acting by the usual integer matrices on the square of a
smooth Weierstrass cubic. Transport transpose through conjugation by
diag(1,2) in the real splitting. This involution is fixed in advance.

We rule out a stronger possibility on geometric points. A principal
polarization gives an isomorphism λ to the dual surface. For every
integral endomorphism X, its Rosati adjoint is the integral endomorphism
λ⁻¹ Xᵛ λ. We allow any additive equivalence λ to any abelian group and
any family of additive maps in the dual slots. Even these cannot obey
the specified adjoint identities after tensoring with ℚ.

This addresses the question as stated. A prescribed order-stable
involution or a division quaternion algebra would impose extra hypotheses.
-/

namespace OMA.S_mo_93591
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical TensorProduct

abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R

def inc : M ℤ →ₐ[ℤ] M ℚ :=
  { (algebraMap ℤ ℚ).mapMatrix with commutes' := fun z => by simp }

def realMap : M ℚ →+* M ℝ := (algebraMap ℚ ℝ).mapMatrix

def split (A : M ℝ) : M ℝ :=
  !![A 0 0, A 0 1 / 2; 2 * A 1 0, A 1 1]

def adj (A : M ℚ) : M ℚ :=
  !![A 0 0, 4 * A 1 0; A 0 1 / 4, A 1 1]

def curve (K : Type) [Field K] : Affine K := ⟨1,-1/4,0,1,0⟩

abbrev pts (K : Type) [Field K] := Fin 2 → (curve K).Point

def rational {G : Type} [AddCommGroup G] :
    AddMonoid.End G →ₗ[ℤ] ℚ ⊗[ℤ] AddMonoid.End G :=
  TensorProduct.mk ℤ ℚ (AddMonoid.End G) 1

def compatible {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (i : M ℤ →+* AddMonoid.End G) (e : G ≃+ D) (dual : M ℤ → AddMonoid.End D) : Prop :=
  ∀ X Y : M ℤ, ∀ n : ℕ, 0 < n → n • adj (inc X) = inc Y →
    n • rational (e.symm.toAddMonoidHom.comp ((dual X).comp e.toAddMonoidHom)) =
      rational (i Y)

theorem main :
    Function.Injective inc ∧ Module.Finite ℤ inc.range ∧
    Submodule.span ℚ (inc.range : Set (M ℚ)) = ⊤ ∧
    (∀ O : Subalgebra ℤ (M ℚ), Module.Finite ℤ O → inc.range ≤ O → O = inc.range) ∧
    (∃ s : M ℝ ≃ₐ[ℝ] M ℝ, (∀ A, s A = split A) ∧
      ∀ A, s (realMap (adj A)) = (s (realMap A))ᵀ) ∧
    Function.Involutive adj ∧ (∀ X Y, adj (X*Y) = adj Y * adj X) ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K], (curve K).IsElliptic ∧
      ∃ i : M ℤ →+* AddMonoid.End (pts K),
        (∀ X v j, i X v j = ∑ k, X j k • v k) ∧ Function.Injective i ∧
        ∀ (D : Type) [AddCommGroup D] (e : pts K ≃+ D) (dual : M ℤ → AddMonoid.End D),
          ¬ compatible i e dual := by
  sorry
end
end OMA.S_mo_93591
