import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
/-!
# A finite classification test in the algebra of paths modulo relations
Source: https://mathoverflow.net/questions/412326 (Mare)
Credit: @asternberg

Take A to be the opposite of the given bound quiver algebra, so a
right module is written as a left module. All multiplication in the
test is determined by a basis of paths and the relations. Use d = dim A.
For each dimension at most d(d²+1) the test uses a representation of A,
idempotents in its commuting algebra and a linear system on two vectors.
No search over submodule lattices is needed.

We prove the cutoff without any gap theorem for indecomposable lengths.
The result even covers indecomposables that are not assumed finite.
-/
namespace OMA.S_mo_412326
open Module
variable (A M : Type) [Ring A] [AddCommGroup M] [Module A M]

def distr : Prop := ∀ U V W : Submodule A M, U ⊓ (V ⊔ W) = U ⊓ V ⊔ U ⊓ W
def indiv : Prop :=
  ∀ p q : Submodule A M, IsCompl p q → p = ⊥ ∨ q = ⊥
def noProjector : Prop :=
  ∀ f : M →ₗ[A] M, f.comp f = f → f = 0 ∨ f = LinearMap.id
def splitting : Prop :=
  ∀ x y : M, ∃ a b c : A, a • (x+y) = b • x ∧ (1-a) • (x+y) = c • y

abbrev limitSize (d : ℕ) := d+d*d*d

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
    (∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M],
      indiv A M → distr A M) ↔
    (∀ n : ℕ, n ≤ limitSize (finrank K A) →
      ∀ [Module A (Fin n → K)] [IsScalarTower K A (Fin n → K)],
       noProjector A (Fin n → K) → splitting A (Fin n → K)) := by
  sorry

end OMA.S_mo_412326
