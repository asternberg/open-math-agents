import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.Fpqc
/-!
# Recovering a base and testing a projective-line bundle
Source: https://mathoverflow.net/questions/428534
Credit: @asternberg

A projective-line bundle means a Zariski locally trivial bundle.
Use the absolute projective line over the integers, so U × P¹ is
the projective line over U. No smoothness or projectivity of the
given scheme is needed. We give two ways to recover a candidate base
and a test by relative coordinate maps on a cover.

The fixed scheme of an idempotent is a base candidate with a section.
More generally the kernel pair of a flat quasi-compact surjection
recovers the base as its categorical quotient. Any two candidates for
a given relation are uniquely isomorphic compatibly with the projections.
For any candidate the criterion tests a family of morphisms to P¹ by
flatness, quasi-compactness, surjectivity and the monomorphism condition
on their relative graphs. It does not require an inverse as input.
-/
namespace OMA.S_mo_428534
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

def PLine : Scheme.{0} := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) := MvPolynomial.gradedAlgebra
  exact Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)

variable {X S R : Scheme.{0}}
def bundle (q : X ⟶ S) : Prop :=
  ∃ 𝒰 : S.OpenCover.{0}, ∀ i, ∃ e : pullback q (𝒰.f i) ≅ (𝒰.X i ⨯ PLine),
    e.hom ≫ prod.fst = pullback.snd q (𝒰.f i)
def test (q : X ⟶ S) : Prop :=
  ∃ 𝒰 : S.OpenCover.{0}, ∀ i, ∃ z : pullback q (𝒰.f i) ⟶ PLine,
    let m := prod.lift (pullback.snd q (𝒰.f i)) z
    Flat m ∧ QuasiCompact m ∧ Surjective m ∧ Mono m

def baseFor (a b : R ⟶ X) (q : X ⟶ S) : Prop :=
  a ≫ q = b ≫ q ∧ ∀ (W : Scheme.{0}) (h : X ⟶ W), a ≫ h = b ≫ h →
    ∃! g : S ⟶ W, q ≫ g = h

theorem main :
    (∀ (X S : Scheme.{0}) (q : X ⟶ S), test q ↔ bundle q) ∧
    (∀ (X : Scheme.{0}) (e : X ⟶ X), e ≫ e = e →
      ∃ q : X ⟶ equalizer e (𝟙 X),
        q ≫ equalizer.ι e (𝟙 X) = e ∧ equalizer.ι e (𝟙 X) ≫ q = 𝟙 _ ∧
        baseFor e (𝟙 X) q ∧ (test q ↔ bundle q)) ∧
    (∀ (X S : Scheme.{0}) (q : X ⟶ S), Flat q → QuasiCompact q → Surjective q →
      baseFor (pullback.fst q q) (pullback.snd q q) q) ∧
    ∀ (X R S T : Scheme.{0}) (a b : R ⟶ X) (q : X ⟶ S) (p : X ⟶ T),
      baseFor a b q → baseFor a b p → ∃! e : S ≅ T, q ≫ e.hom = p := by
  sorry
end
end OMA.S_mo_428534
