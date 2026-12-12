import OMAStatements.S_mo_151345

open Complex
namespace OMA.S_mo_151345
noncomputable section

def per : ℂ := 2 * Real.pi * I
lemma per_ne : per ≠ 0 := by
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold per
  exact mul_ne_zero (mul_ne_zero (by norm_num) h) I_ne_zero

lemma mult_add (s t : ℂ) : mult (s+t) = mult s * mult t :=
  Units.ext (exp_add _ _)
lemma mult_zero : mult 0 = 1 := Units.ext exp_zero
lemma mult_per : mult per = 1 := Units.ext exp_two_pi_mul_I

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [MulAction ℂˣ X]
variable {ev : X → V →ₗ[ℂ] ℂ} {D : V →ₗ[ℂ] V}

def obs (ev : X → V →ₗ[ℂ] ℂ) (x : X) (μ : ℂ) (f : V) (z : ℂ) :=
  exp (-μ*z) * ev (mult z • x) f

lemma transport (gen : generates ev D) (x : X) (μ : ℂ) (f : V) (z : ℂ) :
    HasDerivAt (obs ev x μ f) (obs ev x μ (boundary D μ f) z) z := by
  have h : HasDerivAt (fun t => ev (mult t • x) f) (ev (mult z • x) (D f)) z := by
    have e := (gen (mult z • x) f)
    have h1 : HasDerivAt (fun t : ℂ => t-z) 1 z := (hasDerivAt_id' z).sub_const z
    have a := e
    rw [← show z-z=0 by simp] at a
    have c := a.comp z (h := fun t => t-z) h1
    simp only [Function.comp_def,← mul_smul,← mult_add,sub_add_cancel,mul_one] at c
    exact c
  have g := ((hasDerivAt_id' z).const_mul (-μ)).cexp
  have eq : obs ev x μ (boundary D μ f) z =
      exp (-μ*z)*(-μ*1) * ev (mult z • x) f + exp (-μ*z)*ev (mult z • x) (D f) := by
    simp [obs,boundary]
    ring
  rw [eq]
  exact g.mul h

lemma moving (gen : generates ev D) (x : X) (μ : ℂ) (f : V) (a : ℂ)
    (c : ∀ z, obs ev x μ (boundary D μ f) z = a) (t : ℂ) :
    obs ev x μ f t = ev x f + a*t := by
  let F := fun z => obs ev x μ f z - a*z
  have h (z) : HasDerivAt F 0 z := by
    have h0 := (transport gen x μ f z).sub ((hasDerivAt_id' z).const_mul a)
    rw [c,mul_one,sub_self] at h0
    exact h0
  have eq := is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) t 0
  dsimp [F] at eq
  rw [sub_eq_iff_eq_add] at eq
  simpa [obs,mult_zero] using eq

lemma constantObs (gen : generates ev D) (x : X) (μ : ℂ) (f : V)
    (hf : f ∈ LinearMap.ker (boundary D μ)) (z : ℂ) : obs ev x μ f z = ev x f := by
  simpa using moving gen x μ f 0 (fun t => by
    rw [LinearMap.mem_ker.mp hf]
    simp [obs]) z

lemma resonance (gen : generates ev D) (x : X) (μ : ℂ) (f : V)
    (hf : f ∈ LinearMap.ker (boundary D μ)) (hne : ev x f ≠ 0) :
    exp (-μ*per) = 1 := by
  have h := constantObs gen x μ f hf per
  simp only [obs,mult_per,one_smul] at h
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

end
end OMA.S_mo_151345

open OMA.S_mo_151345 Polynomial
namespace OMA.S_mo_151345
theorem homological (X V : Type) [MulAction ℂˣ X] [AddCommGroup V] [Module ℂ V]
    (ev : X → V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
    (sep : ∀ f, (∀ x, ev x f = 0) → f = 0) (gen : generates ev D) (μ : ℂ) :
    Disjoint (LinearMap.ker (boundary D μ)) (LinearMap.range (boundary D μ)) ∧
    ((∀ n : ℤ, μ ≠ (n:ℂ)) → LinearMap.ker (boundary D μ) = ⊥) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro f hf ⟨g,eq⟩
    apply sep
    intro x
    by_contra h
    have t := resonance gen x μ f hf h
    have e := moving gen x μ g (ev x f) (fun z => by rw [eq]; exact constantObs gen x μ f hf z) per
    simp only [obs,t,one_mul,mult_per,one_smul] at e
    apply mul_ne_zero h per_ne
    linear_combination -e
  · intro nonint
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    apply sep
    intro x
    by_contra h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (resonance gen x μ f hf h)
    have hu : -μ = n := mul_right_cancel₀ per_ne hn
    exact nonint (-n) (by push_cast;linear_combination -hu)
end OMA.S_mo_151345

theorem OMA.solution : type_of% @OMA.S_mo_151345.main := by
  have h : (1 : ℂ[X]) ∈ LinearMap.ker (boundary derivative 0) ⊓ LinearMap.range (boundary derivative 0) := by
    exact ⟨by simp [boundary],⟨X,by simp [boundary]⟩⟩
  refine ⟨homological,h,?_⟩
  rintro ⟨A,hA⟩
  letI := A
  have sep : ∀ f : ℂ[X], (∀ x : ℂ, (aeval x).toLinearMap f = 0) → f = 0 := by
    intro f hf
    exact Polynomial.funext fun x => by simpa using hf x
  have b := (homological ℂ ℂ[X] (fun x => (aeval x).toLinearMap) derivative sep hA 0).1
  exact one_ne_zero (Submodule.disjoint_def.mp b _ h.1 h.2)
