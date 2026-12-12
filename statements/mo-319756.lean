import Mathlib

/-!
# An isolated normal threefold whose general strict transform is singular
Source: https://mathoverflow.net/questions/319756
Credit: @asternberg

Take the full section cone of 𝒪(2P) ⊠ 𝒪(1) on C × ℙ¹ for a
non-Weierstrass point P of a genus-four curve. The degree-one
space has fixed divisor twice the ruling over P, and degree two
has it four times. In fibre coordinate z and local base coordinate u
the strict equation has form u²A + z u⁴B + z²C. We check its unique
division from the total equation and its vanishing first jet along
every tangent direction. The final coefficient test distinguishes
this from the case when the quadratic-degree generators remove
the singularity.
-/
namespace OMA.S_mo_319756
open PowerSeries
theorem main : ∀ (R : Type) [Field R] (u z A B C : R⟦X⟧),
    constantCoeff u = 0 → constantCoeff z = 0 →
    (∀ H : R⟦X⟧, z ≠ 0 → z*H=z*u^2*A + z^2*u^4*B + z^3*C →
      H=u^2*A + z*u^4*B + z^2*C ∧ X^2 ∣ H ∧ coeff 1 H=0) ∧
    coeff 1 (u^2*A+z*B+z^2*C) = coeff 1 z * constantCoeff B := by
  sorry
end OMA.S_mo_319756
