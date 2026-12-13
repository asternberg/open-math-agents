import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# A loop definition of strong local integrability at Hölder regularity
Source https://mathoverflow.net/questions/325660
Credit: @asternberg

Apply on a convex open coordinate neighborhood of each point, shrinking
as necessary. V x is the complex distribution in the chart written on
E + iE. Y is the real coordinate space of q complex first integrals.
No real-rank condition is put on V + conjugate(V).

Test a Hölder coframe on finite polygons by left endpoint sums. There
is no derivative or primitive in this test. The theorem identifies it
exactly with existence of first integrals with Hölder differential.
One can require any additional regularity R of the coframe, in
particular smoothness to recover the original smooth definition.
-/
namespace OMA.S_mo_325660
noncomputable section
open Set
abbrev Y (q : ℕ) := (Fin q × Bool) → ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
def extendC (a : E →L[ℝ] Y q) (v : E × E) : Fin q → ℂ := fun j =>
  ⟨a v.1 (j,false) - a v.2 (j,true), a v.1 (j,true) + a v.2 (j,false)⟩

def frame (U : Set E) (V : E → Set (E × E)) (a : E → E →L[ℝ] Y q) : Prop :=
  ∀ x ∈ U, Function.Surjective (extendC (a x)) ∧ V x = {v | extendC (a x) v = 0}

def holder (U : Set E) (g : ℝ) (a : E → E →L[ℝ] Y q) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, ‖a y - a x‖ ≤ C * ‖y - x‖ ^ g

inductive Walk {X : Type} (w : X → X → ℝ) (x : X) : X → ℝ → Prop
| nil : Walk w x x 0
| step {y z : X} {c : ℝ} : Walk w x y c → Walk w x z (c + w y z)

def weight (U : Set E) (g K : ℝ) (a : E → E →L[ℝ] Y q)
    (i : Fin q × Bool) (x y : U) : ℝ :=
  (a x (y.val - x.val)) i + K * ‖y.val - x.val‖ ^ g * ‖y.val - x.val‖

def polygon (U : Set E) (g : ℝ) (a : E → E →L[ℝ] Y q) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i x c, Walk (weight U g K a i) x x c → 0 ≤ c

open scoped ContDiff
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E), IsOpen U → Convex ℝ U →
    ∀ (V : E → Set (E × E)) (q : ℕ) (g : ℝ), 0 < g →
    ∀ (R : (E → E →L[ℝ] Y q) → Prop),
    (∃ a, R a ∧ frame U V a ∧ holder U g a ∧ polygon U g a) ↔
    (∃ a, R a ∧ frame U V a ∧ holder U g a ∧
      ∃ F : E → Y q, (∀ x ∈ U, HasFDerivAt F (a x) x) ∧
        (ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ F U)) := by
  sorry
end
end OMA.S_mo_325660
