import Mathlib

/-!
# An explicit very ample strict transform in graph coordinates

Source: https://mathoverflow.net/questions/287528
Credit: @asternberg

Sufficient condition. In a projective embedding of the integral variety
take degree d forms gⱼ defining the centre scheme-theoretically, d positive.
Suppose Y has equation h = ∑ cᵢⱼ xᵢ gⱼ, nonzero on the cone. In the Segre
coordinates Wᵢⱼ of the blow-up graph, let L=∑ cᵢⱼ Wᵢⱼ. Require one column
polynomial gⱼ(W·ⱼ) to be a non-zero-divisor on the graph modulo L.
This test uses only polynomial ideal membership before saturation.

R is the homogeneous coordinate ring of X and x the coordinate sections.
The graph has ideal ker(graph). Indeed the graph off the centre has
coordinates xᵢ gⱼ, and taking polynomial relations gives its closure.
The theorem works in any domain, without smoothness. A homogeneous form
is encoded by the coefficients of all ordered monomials of length d.

The strict transform is the closure of Y away from the centre. Its ideal
in graph coordinates is the intersection of the contractions of the
chart equations from the opens gⱼ(W·ⱼ) ≠ 0. Membership after inverting
one element means membership after multiplying by some power. The result
identifies that ideal exactly with the graph ideal plus one nonzero
linear equation. This exhibits the strict transform as a hyperplane
section in the given projective embedding, hence very ample.
-/

namespace OMA.S_mo_287528
open MvPolynomial
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n r d : ℕ}
abbrev Forms (K : Type) (n r d : ℕ) := Fin r → (Fin d → Fin n) → K
abbrev Coeff (K : Type) (n r : ℕ) := Fin n × Fin r → K
abbrev W (K : Type) (n r : ℕ) [Field K] := MvPolynomial (Fin n × Fin r) K

def gen (g : Forms K n r d) (j : Fin r) : MvPolynomial (Fin n) K :=
  ∑ f, C (g j f) * ∏ l, X (f l)
def equation (g : Forms K n r d) (c : Coeff K n r) : MvPolynomial (Fin n) K :=
  ∑ a, C (c a) * X a.1 * gen g a.2
def linear (c : Coeff K n r) : W K n r := ∑ a, C (c a) * X a
def graph (x : Fin n → R) (g : Forms K n r d) : W K n r →ₐ[K] R :=
  aeval fun a => x a.1 * aeval x (gen g a.2)
def column (j : Fin r) (h : MvPolynomial (Fin n) K) : W K n r :=
  rename (fun i => (i,j)) h
def gate (g : Forms K n r d) (j : Fin r) := column j (gen g j)
def cut (x : Fin n → R) (g : Forms K n r d) (h : W K n r) : Ideal (W K n r) :=
  RingHom.ker (graph x g) ⊔ Ideal.span {h}
def strict (x : Fin n → R) (g : Forms K n r d) (h : MvPolynomial (Fin n) K) :
    Set (W K n r) :=
  {F | ∀ j : Fin r, ∃ m : ℕ, gate g j ^ m * F ∈ cut x g (column j h)}
def test (x : Fin n → R) (g : Forms K n r d) (c : Coeff K n r) :=
  ∃ j, ∀ F : W K n r, gate g j * F ∈ cut x g (linear c) → F ∈ cut x g (linear c)

/-- The affine chart of the Segre embedding at an entry normalized
to 1. The equations are the rank-one minors. The row and column at
the pivot give polynomial inverse coordinates, including on the
exceptional divisor. -/
def segreChart (K : Type) [Field K] (n r : ℕ) : Prop :=
  ∀ i₀ : Fin n, ∀ j₀ : Fin r,
   (∀ w : Fin n × Fin r → K, w (i₀,j₀) = 1 →
     ((∀ i k j l, w (i,j)*w (k,l) = w (i,l)*w (k,j)) ↔
      ∀ i j, w (i,j) = w (i,j₀) * w (i₀,j))) ∧
   (∀ (a : Fin n → K) (b : Fin r → K), a i₀=1 → b j₀=1 →
     (∀ i, a i*b j₀=a i) ∧ (∀ j, a i₀*b j=b j))

theorem main : ∀ (K R : Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    (n r d : ℕ), 0 < d → ∀ (x : Fin n → R) (g : Forms K n r d) (c : Coeff K n r),
    aeval x (equation g c) ≠ 0 → test x g c →
      segreChart K n r ∧
      (∀ j, graph x g (gate g j) ≠ 0 ↔ aeval x (gen g j) ≠ 0) ∧
      (linear c).IsHomogeneous 1 ∧ graph x g (linear c) ≠ 0 ∧
      strict x g (equation g c) = (cut x g (linear c) : Set (W K n r)) := by
  sorry
end
end OMA.S_mo_287528
