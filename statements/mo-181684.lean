import Mathlib

/-!
# An anticanonical abelian surface fibration with nonproduct generic fibre
Source: https://mathoverflow.net/questions/181684
Credit: @asternberg

Use y²=x³+t x²+(1+t⁴)x. Its minimal elliptic surface is paired
with a constant elliptic curve, then divided by a diagonal 2-torsion
translation. We check the discriminant, the good infinity chart, the
multiplicative bad fibres, and translation on the affine chart.
Both elliptic subgroups of the quotient contain the same nonzero
point. Any map to a product of elliptic curves would have to kill
that point in every coordinate by nonisogeny.
-/
namespace OMA.S_mo_181684
def W (a b : ℂ) : WeierstrassCurve ℂ := ⟨0,a,0,b,0⟩
theorem main :
    (∀ a b : ℂ, (W a b).Δ = 16*b^2*(a^2-4*b) ∧ (W a b).c₄ = 16*(a^2-3*b)) ∧
    (W 0 1).Δ ≠ 0 ∧
    (∀ t : ℂ, (W t (1+t^4)).Δ = 0 → (W t (1+t^4)).c₄ ≠ 0) ∧
    (∀ a b x y : ℂ, x ≠ 0 → y^2=x^3+a*x^2+b*x →
      (-b*y/x^2)^2=(b/x)^3+a*(b/x)^2+b*(b/x)) ∧
    ∀ (G A B : Type) [Zero G] [Zero A] [Zero B] (p : G) (f : G → A × B),
      p ≠ 0 → f 0 = 0 → (f p).1 = 0 → (f p).2 = 0 → ¬ Function.Injective f := by
  sorry
end OMA.S_mo_181684
