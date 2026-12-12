import Mathlib

/-!
# Descent of an isomorphism of two products to the original field

Source: https://mathoverflow.net/questions/300406 (Dimitri Koshelev)
Credit: @asternberg

This is a criterion using an arbitrary geometric product isomorphism θ
as in the question. Work over the given ground field k and an extension K
where θ is defined. In particular k can be the field with p² elements,
K its algebraic closure and the four factors the four given curves.
No compatibility with the product polarizations is required.

Vary only a geometric automorphism of the source product over K. For each
candidate compose with θ and compare the two maps to the target on the
double overlap of the cover of the source. This single equality is both
necessary and sufficient. There is no condition on the inverse. A witness
gives the unique descended map, with its inverse, by the equalizer
construction in the proof. No ground-field map is part of the test.

All four factors are arbitrary schemes over the ground field since the
argument needs only the geometric isomorphism supplied in the question.
The test need not be a bounded search in the geometric automorphism group.
-/

namespace OMA.S_mo_300406
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

variable {X Y S U : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S) (p : U ⟶ S)

def agrees (v : pullback x p ⟶ pullback y p) : Prop :=
  pullback.fst (pullback.fst x p) (pullback.fst x p) ≫ v ≫ pullback.fst y p =
  pullback.snd (pullback.fst x p) (pullback.fst x p) ≫ v ≫ pullback.fst y p

/-- Both maps are recovered uniquely from a single overlap test on v. -/
def recovers (v : pullback x p ≅ pullback y p) (a : X ≅ Y) : Prop :=
  a.hom ≫ y = x ∧
  pullback.fst x p ≫ a.hom = v.hom ≫ pullback.fst y p ∧
  pullback.fst y p ≫ a.inv = v.inv ≫ pullback.fst x p

def test (θ : pullback x p ≅ pullback y p) (b : Aut (pullback x p)) : Prop :=
  b.hom ≫ pullback.snd x p = pullback.snd x p ∧ agrees x y p (b.hom ≫ θ.hom)

def criterion : Prop :=
  ∀ θ : pullback x p ≅ pullback y p,
    θ.hom ≫ pullback.snd y p = pullback.snd x p →
    ((∃ a : X ≅ Y, a.hom ≫ y = x) ↔ ∃ b, test x y p θ b) ∧
    (∀ b, test x y p θ b → ∃! a, recovers x y p (b ≪≫ θ) a) ∧
    (∀ a : X ≅ Y, a.hom ≫ y = x → ∃! b, test x y p θ b ∧ recovers x y p (b ≪≫ θ) a)

theorem main :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K],
    ∀ (E₁ E₂ E₃ E₄ : Scheme.{0})
      (f₁ : E₁ ⟶ Spec (CommRingCat.of k)) (f₂ : E₂ ⟶ Spec (CommRingCat.of k))
      (f₃ : E₃ ⟶ Spec (CommRingCat.of k)) (f₄ : E₄ ⟶ Spec (CommRingCat.of k)),
    criterion (pullback.fst f₁ f₂ ≫ f₁) (pullback.fst f₃ f₄ ≫ f₃)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  sorry

end
end OMA.S_mo_300406
