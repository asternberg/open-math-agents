import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Iterated linear frames from higher frames
Source https://mathoverflow.net/questions/465982
Credit: @asternberg

In coordinates let V be the ambient space of the current iterated
frame bundle (an open set), T the current iterated tangent space.
The next ambient spaces are V × End(V) and T × T. A frame (p,A)
is read by all maps (p,A) ↦ (r p, r (A e)) where r is a previous
reading and e varies through V. These maps separate points.

We represent jets by their action on iterated tangent vectors above
the source. Holonomic data come from a single smooth map by iterated
differentiation. For nonholonomic data, take one derivative of a
smoothly varying choice of lower jets. The choice is allowed to vary
independently from point to point. The sole input to higher is the induced
tangent map. Existence and smoothness of the frame lift at each
positive stage are proved by finite-dimensional reconstruction.
The lower representatives do not have to agree on neighboring fibres. We use smooth ambient representatives
of germs, requiring inverse identities only on the relevant fibre.

The last assertion is the associated bundle in transition coordinates.
Take all higher frames at a given base point as indices. Prescription
in any one frame uniquely determines a compatible family, using only
the higher transition jets. Arbitrary subsets of charts also work.
-/
namespace OMA.S_mo_465982
noncomputable section
open scoped ContDiff

structure Model where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  [fd : FiniteDimensional ℝ carrier]
instance modelNorm (A : Model) : NormedAddCommGroup A.carrier := A.normed
instance modelSpace (A : Model) : NormedSpace ℝ A.carrier := A.space
instance modelFd (A : Model) : FiniteDimensional ℝ A.carrier := A.fd
instance : CoeSort Model Type := ⟨Model.carrier⟩

abbrev Model.fr (A : Model) : Model := ⟨A × (A →L[ℝ] A)⟩
abbrev Model.tg (A : Model) : Model := ⟨A × A⟩

def frame {A : Model} (f : A → A) (p : A.fr) : A.fr :=
  (f p.1,(fderiv ℝ f p.1).comp p.2)
def tangent {A : Model} (f : A → A) (p : A.tg) : A.tg :=
  (f p.1,fderiv ℝ f p.1 p.2)

structure Level (E : Model) where
  V : Model
  T : Model
  foot : V → E
  base : T → E
  good : V → Prop
  I : Type
  read : I → V →L[ℝ] T

variable {E : Model}
def Level.up (L : Level E) : Level E where
  V := L.V.fr
  T := L.T.tg
  foot := fun p => L.foot p.1
  base := fun w => L.base w.1
  good := fun p => L.good p.1 ∧ Function.Bijective p.2
  I := L.I × L.V
  read := fun ⟨j,e⟩ =>
    ((L.read j).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((L.read j).comp ((ContinuousLinearMap.apply ℝ L.V e).comp (ContinuousLinearMap.snd ℝ _ _)))

def level (E : Model) : ℕ → Level E
  | 0 => ⟨E,E,id,id,fun _ => True,Unit,fun _ => ContinuousLinearMap.id ℝ E⟩
  | n+1 => (level E n).up

abbrev F (E : Model) (n : ℕ) := (level E n).V.carrier
abbrev T (E : Model) (n : ℕ) := (level E n).T.carrier

def FF (f : E → E) : (n : ℕ) → F E n → F E n
  | 0 => f
  | n+1 => frame (A := (level E n).V) (FF f n)
def TT (f : E → E) : (n : ℕ) → T E n → T E n
  | 0 => f
  | n+1 => tangent (A := (level E n).T) (TT f n)

/-- No frame map is part of this input. This is the iterated first-jet
description on tangent coordinates. A representative is specified only
up to its restriction to the specified source fibre. -/
def higher (E : Model) : (n : ℕ) → (T E n → T E n) → Prop
  | 0, _ => True
  | n+1, g =>
    ∃ v : T E n → T E n, ContDiff ℝ ∞ v ∧
      g = tangent (A := (level E n).T) v ∧
      ∀ x : E, ∃ k, higher E n k ∧
        ∀ w, (level E n).base w = x → v w = k w

/-- Simultaneous recursion for a representative and its frame lift. -/
def jet (E : Model) : (n : ℕ) → (F E n → F E n) → (T E n → T E n) → Prop
  | 0, f, g => f = g
  | n+1, f, g =>
    ∃ (u : F E n → F E n) (v : T E n → T E n),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      f = frame (A := (level E n).V) u ∧ g = tangent (A := (level E n).T) v ∧
      ∀ x : E, ∃ h k, jet E n h k ∧
        (∀ p, (level E n).foot p = x → u p = h p) ∧
        ∀ w, (level E n).base w = x → v w = k w

def point (L : Level E) (x : E) (p : L.V) := L.foot p = x ∧ L.good p
def takes (L : Level E) (g : L.T → L.T) (p q : L.V) :=
  ∀ j, L.read j q = g (L.read j p)

theorem main : ∀ (E : Model) (n : ℕ),
    (∀ f : E → E, ContDiff ℝ ∞ f → jet E n (FF f n) (TT f n)) ∧
    (∀ g, higher E n g ↔ ∃! f, jet E n f g) ∧
    (∀ f g, jet E n f g → ∀ p, takes (level E n) g p (f p)) ∧
    (∀ (p q : F E n), (∀ j, (level E n).read j p = (level E n).read j q) → p = q) ∧
    (0 < n → ∀ f g, jet E n f g → ContDiff ℝ ∞ f) ∧
    (∀ f g u v, jet E n f g → jet E n u v → ∀ x : E,
      (∀ w, (level E n).base w = x → g w = v w) →
      ∀ p, (level E n).foot p = x → f p = u p) ∧
    ∀ (B : Type) (x : B → E) (g : B → B → T E n → T E n),
      (∀ i j, higher E n (g i j)) →
      (∀ i j w, (level E n).base w = x i → (level E n).base (g i j w) = x j) →
      (∀ i w, (level E n).base w = x i → g i i w = w) →
      (∀ i j k w, (level E n).base w = x i → g j k (g i j w) = g i k w) →
      ∀ i (p : F E n), point (level E n) (x i) p →
        ∃! a : B → F E n, a i = p ∧
          (∀ j, point (level E n) (x j) (a j)) ∧
          ∀ j k, takes (level E n) (g j k) (a j) (a k) := by
  sorry
end
end OMA.S_mo_465982
