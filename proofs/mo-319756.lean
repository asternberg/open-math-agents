import OMAStatements.S_mo_319756
import Mathlib

open PowerSeries
theorem OMA.solution : type_of% @OMA.S_mo_319756.main := by
  intro R _ u z A B C hu hz
  constructor
  · intro H hn he
    have h : H=u^2*A + z*u^4*B + z^2*C := by
      apply mul_left_cancel₀ hn
      rw [he];ring
    have hd : X^2 ∣ H := by
      rw [h]
      obtain ⟨a,ha⟩ := X_dvd_iff.mpr hu
      obtain ⟨b,hb⟩ := X_dvd_iff.mpr hz
      rw [ha,hb]
      exact ⟨a^2*A + X^3*b*a^4*B+b^2*C,by ring⟩
    exact ⟨h,hd,X_pow_dvd_iff.mp hd 1 (by decide)⟩
  · simp [pow_two,coeff_one_mul,hu,hz]
