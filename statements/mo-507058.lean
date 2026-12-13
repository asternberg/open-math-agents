import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Frobenius on the full p-torsion by one residue test per root

Question by CO2, https://mathoverflow.net/questions/507058
Credit: @asternberg

Use a Dedekind domain R in its fraction field K of characteristic zero
and a maximal ideal P with finite residue field. This includes the ring
of integers of any p-adic local field with arbitrary ramification.
The computation works for every elliptic curve, including those with
good supersingular reduction and with coincident inertia characters.

Take the finite Galois field L containing the geometric p-torsion.
Represent its elements by polynomials in a single generator z.
For a prime Q above P, choose t reducing to a generator of the nonzero
residue classes at Q and to zero at the other conjugates. The retained
roots y of the minimum polynomial of z are selected by a single
congruence on the polynomial representing t. Substituting y in the
polynomials representing the point coordinates gives the entire
arithmetic Frobenius coset. No particular lift is canonical.
-/

namespace OMA.S_mo_507058
noncomputable section
open scoped Classical IntermediateField
open WeierstrassCurve Polynomial

variable {K : Type} [Field K] {R : Subring K} (W : Affine K) (p : ℕ)
abbrev tors (L : Type) [Field L] [Algebra K L] :=
  {P : (W.baseChange L).Point // p • P = 0}

def covers (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ P : tors W p (AlgebraicClosure K), ∃ T : tors W p L,
    Affine.Point.map (W':=W) L.val T.val = P.val

variable {L : Type} [Field L] [Algebra K L]
abbrev ints (R : Subring K) (L : Type) [Field L] [Algebra K L] := integralClosure R L

/-- The complete arithmetic Frobenius condition, including stabilization of Q. -/
def frob (P : Ideal R) (Q : Ideal (ints R L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : ints R L, ∃ v ∈ Q, σ x.val - x.val ^ (Nat.card (R ⧸ P)) = v.val

def inertia (Q : Ideal (ints R L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : ints R L, ∃ v ∈ Q, σ x.val - x.val = v.val

/-- Only the residue of one value is tested, regardless of ramification. -/
def keep (P : Ideal R) (Q : Ideal (ints R L)) (z : L) (f : L → K[X]) (t : ints R L) (y : L) :
    Prop :=
  aeval y (minpoly K z) = 0 ∧
    ∃ v ∈ Q, aeval y (f t.val) - t.val ^ (Nat.card (R ⧸ P)) = v.val

def computes (f : L → K[X]) (y : L) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x v : L, ∀ h : (W.baseChange L).Nonsingular x v,
    p • Affine.Point.some x v h = 0 →
    ∃ h', Affine.Point.map (W':=W) σ.toAlgHom (.some x v h) =
      .some (aeval y (f x)) (aeval y (f v)) h'

def recipe (P : Ideal R) (Q : Ideal (ints R L)) : Prop :=
  ∃ (z : L) (f : L → K[X]) (t : ints R L),
    K⟮z⟯ = ⊤ ∧ (∀ x : L, aeval z (f x) = x) ∧ t ∉ Q ∧
    (∀ x : ints R L, x ∈ Q ∨ ∃ n : ℕ, x - t^n ∈ Q) ∧
    (∃ τ : L ≃ₐ[K] L, frob P Q τ ∧ ∀ σ, frob P Q σ ↔ inertia Q (σ * τ⁻¹)) ∧
    {y | keep P Q z f t y}.Finite ∧
    (∀ y, keep P Q z f t y ↔ ∃ σ, frob P Q σ ∧ σ z = y) ∧
    (∀ σ, frob P Q σ → computes W p f (σ z) σ)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (R : Subring K)
    [IsDedekindDomain R] [IsFractionRing R K] (P : Ideal R) [P.IsMaximal]
    [Finite (R ⧸ P)] (W : Affine K) [W.IsElliptic] (p : ℕ), p.Prime →
    Finite (tors W p (AlgebraicClosure K)) ∧
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      IsGalois K L ∧ covers W p L ∧
      (∃ Q : Ideal (ints R L), Q.IsMaximal ∧ Q.under R = P) ∧
      ∀ Q : Ideal (ints R L), Q.IsMaximal → Q.under R = P → recipe W p P Q := by
  sorry
end
end OMA.S_mo_507058
