import Mathlib.Analysis.Convex.Between
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
/-!
# The information in the two axis lines of a function graph

Source: https://mathoverflow.net/questions/308250 (Hans-Peter Stricker)
Credit: @asternberg

Use real coordinates, restricting the domain to any of the sets in the question.
The actual segments, the supporting lines at a known source, and the
union of all strokes retain different information. The full segments
determine the value at every source. Even symmetry is undetectable
in general from their unmarked union. For the supporting-line version,
keep the two lines at each source but forget their axis labels. A join of coincident points imposes no constraint on a test
point (the determinant vanishes identically). We isolate this degeneracy.
Axis degree counts distinct lines drawn to that node, on the positive grid.
-/

namespace OMA.S_mo_308250

def toX (x y z : ℝ) : Set (ℝ × ℝ) :=
  {p | y*p.1 + (z-x)*p.2 = y*z}

def toY (x y z : ℝ) : Set (ℝ × ℝ) :=
  {p | (z-y)*p.1 + x*p.2 = x*z}

def pairLines (x y z : ℝ) := ({toX x y z, toY x y z} : Set (Set (ℝ × ℝ)))

def mirror (L : Set (Set (ℝ × ℝ))) := (fun l => Prod.swap ⁻¹' l) '' L

def symmetricDrawing (A : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, mirror (pairLines x y (f x y)) = pairLines y x (f y x)

/-- Row-wise concurrence on the projective vertical axis.
The point [u:v] has ordinate u/v, with v=0 for the vertical pencil. -/
def pencils (A : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ∈ A, y ≠ 0 → ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ x ∈ A, (f x y - x)*u = y*f x y*v

def atProduct (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  {L | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*b = n ∧ L = toX a b n}

abbrev Point := ℝ × ℝ

def strokes (x y z : ℝ) : Set (Set Point) :=
  {segment ℝ (x,y) (z,0), segment ℝ (x,y) (0,z)}

def drawing (A : Set ℝ) (f : ℝ → ℝ → ℝ) : Set Point :=
  {p | ∃ x ∈ A, ∃ y ∈ A, p ∈ segment ℝ (x,y) (f x y,0) ∨ p ∈ segment ℝ (x,y) (0,f x y)}

theorem main :
    (∀ x y z w : ℝ, strokes x y z = strokes x y w ↔ z=w) ∧
    (∀ (A : Set ℝ) (f : ℝ → ℝ → ℝ), (∀ x ∈ A, ∀ y ∈ A, f x y = f y x) →
      ∀ p, p ∈ drawing A f ↔ Prod.swap p ∈ drawing A f) ∧
    (∃ f g : ℝ → ℝ → ℝ, (∀ x y, f x y = f y x) ∧ g 2 3 ≠ g 3 2 ∧
      (∀ x y, (f x y=1 ∨ f x y=2) ∧ (g x y=1 ∨ g x y=2)) ∧
      ∀ A : Set ℝ, ({2,3,4,5,6} : Set ℝ) ⊆ A → drawing A f = drawing A g) ∧
    (∀ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) →
       (pairLines x y z = pairLines x y w ↔
         z = w ∨ (x = y ∧ z*w = x*(z+w)))) ∧
    (∀ x y z w : ℝ, z ≠ x →
       ((0,w) ∈ toX x y z ↔ w = z*y/(z-x))) ∧
    (∀ (A : Set ℝ) (f : ℝ → ℝ → ℝ),
       (symmetricDrawing A f ↔ ∀ x ∈ A, ∀ y ∈ A, f x y = f y x) ∧
       (1 ∈ A → (symmetricDrawing A f ∧ pencils A f ↔
          ∃ c : ℝ, ∀ x ∈ A, ∀ y ∈ A, (x ≠ 0 ∨ y ≠ 0) → f x y = c*x*y))) ∧
    (∀ x y : ℝ, toX x 1 (x*1) = {p | p.1 = x} ∧ toY 1 y (1*y) = {p | p.2 = y}) ∧
    (∀ n : ℕ, (atProduct n).ncard = n.divisors.card ∧
      ((atProduct n).ncard = 2 ↔ n.Prime)) := by
  sorry

end OMA.S_mo_308250
