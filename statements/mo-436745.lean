import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# From Frobenius-semilinear modules to commutative Frobenius algebras

Source https://mathoverflow.net/questions/436745
Credit: @asternberg

At a field-valued point take the solutions of F(x) = x and then
functions on that finite set with values in any desired field,
including characteristic zero. Trace is the sum of values.
This construction can lose information. Equivariant linear maps
give pullbacks of algebras, preserving the trace for isomorphisms.
-/
namespace OMA.S_mo_436745
noncomputable section
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev fixed (F : V →+ V) := {x : V // F x = x}

def traceOn (L S : Type) [Field L] [Fintype S] : (S → L) →ₗ[L] L :=
  ∑ i : S, LinearMap.proj i

def onFixed {W : Type} [AddCommGroup W] [Module K W]
    (F : V →+ V) (G : W →+ W) (e : V ≃ₗ[K] W) (he : ∀ x, e (F x) = G (e x)) :
    fixed F → fixed G := fun x => ⟨e x.val,by rw [← he,x.property]⟩

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →+ V), (∀ c : K, ∀ x, F (c • x) = c^p • F x) →
    Finite (fixed F) ∧ Nat.card (fixed F) ≤ p ^ finrank K V ∧
    ∀ (L : Type) [Field L] [Fintype (fixed F)],
      FiniteDimensional L (fixed F → L) ∧
      (∀ a : fixed F → L, (∀ b, traceOn L _ (a*b) = 0) → a = 0) ∧
      ∀ (W : Type) [AddCommGroup W] [Module K W] (G : W →+ W) [Fintype (fixed G)]
        (e : V ≃ₗ[K] W) (he : ∀ x, e (F x) = G (e x)),
        ∃ h : (fixed G → L) ≃ₐ[L] (fixed F → L),
          (∀ a x, h a x = a (onFixed F G e he x)) ∧ ∀ a, traceOn L _ (h a) = traceOn L _ a := by
  sorry
end
end OMA.S_mo_436745
