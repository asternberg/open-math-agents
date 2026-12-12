import OMAStatements.S_mo_181684
import Mathlib

open OMA.S_mo_181684
theorem OMA.solution : type_of% @OMA.S_mo_181684.main := by
  have inv (a b : ℂ) : (W a b).Δ = 16*b^2*(a^2-4*b) ∧ (W a b).c₄ = 16*(a^2-3*b) := by
    simp [W,WeierstrassCurve.Δ,WeierstrassCurve.c₄,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    constructor <;> ring
  refine ⟨inv,by rw [(inv _ _).1];norm_num,?_,?_,?_⟩
  · intro t he hn
    rw [(inv _ _).1] at he
    rw [(inv _ _).2] at hn
    have hz : t^2 = 3*(1+t^4) := sub_eq_zero.mp
      ((mul_eq_zero.mp hn).resolve_left (by norm_num))
    rw [hz,show 3*(1+t^4)-4*(1+t^4)=-(1+t^4) by ring] at he
    have h : 1+t^4=0 := by
      by_contra h
      exact (mul_ne_zero (mul_ne_zero (by norm_num : (16:ℂ) ≠ 0) (pow_ne_zero 2 h)) (neg_ne_zero.mpr h)) he
    rw [h,mul_zero] at hz
    have ht := sq_eq_zero_iff.mp hz
    norm_num [ht] at h
  · intro a b x y hx h
    field_simp
    linear_combination b^2*h
  · intro G A B _ _ _ p f hp hf ha hb hi
    exact hp (hi ((show f p = 0 from Prod.ext ha hb).trans hf.symm))
