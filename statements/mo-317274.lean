import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No uniform bound even in degree two for products of two elliptic curves

Stanley Yao Xiao, https://mathoverflow.net/questions/317274
Credit: @asternberg

Use d = g = 2 and the fixed set of rational primes {2}. The abelian
surfaces are self-products of smooth Weierstrass cubics with their
points at infinity. We describe the surfaces in these product coordinates.
Each factor has an integral model with nonsingular special fibre at
each prime in question, using an actual change of variables over the
specified field. This gives the product model at each such prime.
We include all primes after a finite extension.

For nonisogeny we exclude even arbitrary additive maps of the geometric
point groups with finite kernel commuting with the full action over K.
Every K-isogeny has those properties. No test involving periods, a
classification of endomorphisms, or a converse isogeny theorem is needed.
-/

namespace OMA.S_mo_317274
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical IntermediateField

abbrev F := AlgebraicClosure ℚ

def twist (a : ℕ) : WeierstrassCurve ℤ := ⟨0,0,0,-(a:ℤ)^2,0⟩

/-- An integral equation over K with nonsingular reduction at P. -/
def good (a : ℕ) (K : IntermediateField ℚ F) (P : Ideal (𝓞 K)) : Prop :=
  ∃ V : WeierstrassCurve (𝓞 K), ∃ C : VariableChange K,
    C • (twist a).baseChange K = V.baseChange K ∧ V.Δ ∉ P

abbrev E (a : ℕ) := ((twist a).baseChange F).toAffine.Point
abbrev Surface (a : ℕ) := E a × E a

def action (a : ℕ) (σ : F ≃ₐ[ℚ] F) : Surface a →+ Surface a :=
  let g := Affine.Point.map (W' := (twist a).toAffine) σ.toAlgHom
  g.prodMap g

theorem main : ∀ N : ℕ, ∃ (K : IntermediateField ℚ F) (s : Finset ℕ),
    NumberField K ∧ Module.finrank ℚ K = 2 ∧ N ≤ s.card ∧
    (∀ a ∈ s, ((twist a).baseChange K).IsElliptic ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → (2 : 𝓞 K) ∉ P → good a K P) ∧
      ∃ L : IntermediateField ℚ F, K ≤ L ∧ NumberField L ∧
        ∀ P : Ideal (𝓞 L), P.IsPrime → good a L P) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ¬ ∃ f : Surface a →+ Surface b, {x | f x = 0}.Finite ∧
        ∀ σ ∈ K.fixingSubgroup, ∀ x, f (action a σ x) = action b σ (f x) := by
  sorry
end
end OMA.S_mo_317274
