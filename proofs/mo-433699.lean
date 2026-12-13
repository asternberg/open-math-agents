import OMAStatements.S_mo_433699

namespace OMA.S_mo_433699
noncomputable section
open scoped ContDiff
variable {f g : ℝ → ℝ}

lemma diff (h : ContDiff ℝ ∞ f) (x : ℝ) : DifferentiableAt ℝ f x :=
  h.differentiable (by simp) x
lemma smoothD (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp h).2

lemma subD (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D2 (fun t => f t - g t) = D2 f - D2 g := by
  have e : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => deriv_fun_sub (diff hf t) (diff hg t)
  rw [D2,e,deriv_fun_sub (diff (smoothD hf) _) (diff (smoothD hg) _)]
  rfl

lemma mulD (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    D2 (fun t => c * f t) = c * D2 f := by
  have e : deriv (fun t => c * f t) = fun t => c * deriv f t :=
    funext fun t => deriv_const_mul c (diff hf t)
  rw [D2,e,deriv_const_mul c (diff (smoothD hf) _)]
  rfl

lemma sumD (m : ℕ) (v : ℕ → ℝ → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    D2 (fun t => ∑ i ∈ Finset.range m, v i t) =
    ∑ i ∈ Finset.range m, D2 (v i) := by
  have e : deriv (fun t => ∑ i ∈ Finset.range m, v i t) =
      fun t => ∑ i ∈ Finset.range m, deriv (v i) t :=
    funext fun t => deriv_fun_sum (fun i _ => diff (hv i) t)
  rw [D2,e,deriv_fun_sum (A := fun i => deriv (v i)) (fun i _ => diff (smoothD (hv i)) _)]
  rfl

lemma quad (a b c : ℝ) : D2 (fun t => a + b*t + c*t^2) = 2*c := by
  have e : deriv (fun t => a + b*t + c*t^2) = fun t => b + c*(2*t) := by
    funext t
    rw [deriv_fun_add (by fun_prop) (by fun_prop),deriv_const_add,
      deriv_const_mul b (by fun_prop),deriv_const_mul c (by fun_prop)]
    simp
  rw [D2,e,deriv_const_add,deriv_const_mul c (by fun_prop),deriv_const_mul (2:ℝ) (by fun_prop)]
  simp [mul_comm]

lemma polynomial (a b c x : ℝ) : D2 (fun t => a + b*(x+t) + c*(x+t)^2) = 2*c := by
  have e : (fun t : ℝ => a + b*(x+t) + c*(x+t)^2) =
      fun t => (a+b*x+c*x^2)+(b+2*c*x)*t+c*t^2 := by funext t; ring
  rw [e,quad]

lemma affine (b c : ℝ) : D2 (fun t => b+c*t) = 0 := by
  simpa using quad b c 0
end
end OMA.S_mo_433699

namespace OMA.S_mo_433699
noncomputable section
open scoped ContDiff

lemma assemble (m : ℕ) (v : ℕ → ℝ → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (c d : ℝ) :
    D2 (fun t => (m:ℝ)⁻¹ * ((∑ i ∈ Finset.range m, v i t) - (c+d*t))) =
      (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, D2 (v i) := by
  have s : ContDiff ℝ ∞ (fun t => ∑ i ∈ Finset.range m, v i t) :=
    ContDiff.sum fun i _ => hv i
  rw [mulD _ (s.sub (by fun_prop : ContDiff ℝ ∞ (fun t => c+d*t))),
    subD s (by fun_prop),sumD m v hv,affine,sub_zero]

lemma lapMean (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (m : ℕ) (a b : ℝ) (p : P) :
    lap (mean u m a b) p = (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, lap u (turn i p) := by
  let x (i : ℕ) (t : ℝ) := u ((turn i p).1+t,(turn i p).2)
  let y (i : ℕ) (t : ℝ) := u ((turn i p).1,(turn i p).2+t)
  have hx (i : ℕ) : ContDiff ℝ ∞ (x i) := by unfold x; fun_prop
  have hy (i : ℕ) : ContDiff ℝ ∞ (y i) := by unfold y; fun_prop
  have e : (fun t => mean u m a b (p.1+t,p.2)) = fun t =>
      (m:ℝ)⁻¹ * ((∑ i ∈ Finset.range m, x i t) - (p.1*(a+b*p.2)+(a+b*p.2)*t)) := by
    funext t
    simp only [mean,x,turn,add_right_comm p.1 t]
    ring
  have k : (fun t => mean u m a b (p.1,p.2+t)) = fun t =>
      (m:ℝ)⁻¹ * ((∑ i ∈ Finset.range m, y i t) - (p.1*(a+b*p.2)+p.1*b*t)) := by
    funext t
    simp only [mean,y,turn]
    ring
  rw [lap,e,k,assemble m x hx,assemble m y hy,← mul_add,← Finset.sum_add_distrib]
  rfl

lemma down (u : P → ℝ) (m : ℕ) (a b : ℝ) (h : ∀ p, u (turn m p) = u p + (a+b*p.2)) :
    Function.Periodic (mean u m a b) e := by
  intro p
  have eq (i : ℕ) : turn i (p+e) = turn (i+1) p := by
    simp only [e,turn,Prod.fst_add,Prod.snd_add,Nat.cast_add,Nat.cast_one,add_zero]
    congr 1
    ring
  have k := (Finset.sum_range_succ (fun i => u (turn i p)) m).symm.trans
    (Finset.sum_range_succ' (fun i => u (turn i p)) m)
  rw [h,show turn 0 p = p by simp [turn]] at k
  simp only [mean,eq]
  simp only [e,Prod.fst_add,Prod.snd_add,add_zero]
  congr 1
  linarith

lemma smooth (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (m : ℕ) (a b : ℝ) :
    ContDiff ℝ ∞ (mean u m a b) := by
  have h : ContDiff ℝ ∞ (fun p : P => ∑ i ∈ Finset.range m, u (turn i p)) := by
    apply ContDiff.sum
    intro i _
    unfold turn
    fun_prop
  exact contDiff_const.mul (h.sub (by fun_prop : ContDiff ℝ ∞ (fun p : P => p.1*(a+b*p.2))))

lemma exampleLap (c : ℝ) (p : P) : lap (family c) p = 2*c := by
  have x : (fun t => family c (p.1+t,p.2)) =
      fun t => (p.1*p.2+c*p.2^2)+p.2*t := by funext t; simp only [family]; ring
  have y : (fun t => family c (p.1,p.2+t)) =
      fun t => 0+p.1*(p.2+t)+c*(p.2+t)^2 := by simp [family]
  rw [lap,x,y,affine,polynomial,zero_add]
end
end OMA.S_mo_433699

namespace OMA.S_mo_433699
noncomputable section
open scoped ContDiff
lemma area (u : P → ℝ) (p : P) : 0 < scale u p := Real.exp_pos _
lemma density (u : P → ℝ) (p : P) : K u p * scale u p = -lap u p :=
  div_mul_cancel₀ _ (area u p).ne'

lemma identityK (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (m : ℕ) (a b : ℝ) (p : P) :
    K (mean u m a b) p * scale (mean u m a b) p =
      (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, K u (turn i p) * scale u (turn i p) := by
  simp only [density,lapMean u hu,Finset.sum_neg_distrib,mul_neg]

lemma signs (u v : P → ℝ) (m : ℕ) (hm : 0<m)
    (k : ∀ p, K v p * scale v p =
      (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, K u (turn i p) * scale u (turn i p)) :
    ((∀ p, K u p > 0) → ∀ p, K v p > 0) ∧
    ((∀ p, K u p < 0) → ∀ p, K v p < 0) ∧
    ((∀ p, K u p = 0) → ∀ p, K v p = 0) := by
  have h0 : 0 < (m:ℝ)⁻¹ := by positivity
  have ne : (Finset.range m).Nonempty := ⟨0,Finset.mem_range.mpr hm⟩
  refine ⟨?_,?_,?_⟩
  · intro h p
    apply (mul_lt_mul_iff_left₀ (area v p)).mp
    rw [zero_mul,k]
    exact mul_pos h0 (Finset.sum_pos (fun i _ => mul_pos (h _) (area _ _)) ne)
  · intro h p
    apply (mul_lt_mul_iff_left₀ (area v p)).mp
    rw [zero_mul,k]
    exact mul_neg_of_pos_of_neg h0 (Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (h _) (area _ _)) ne)
  · intro h p
    apply mul_right_cancel₀ (area v p).ne'
    rw [k]
    simp [h]

lemma definite (v : Cylinder → ℝ) (p : Cylinder) (z : P) (hz : z ≠ 0) :
    0 < metric v p z z := by
  apply mul_pos (Real.exp_pos _)
  by_cases h : z.1 = 0
  · have ne : z.2 ≠ 0 := fun k => hz (Prod.ext h k)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr ne)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

lemma descendK (v : Cylinder → ℝ) : ∃ κ : Cylinder → ℝ, K (v ∘ q) = κ ∘ q := by
  have h (p : P) : (v ∘ q) (p+e) = (v ∘ q) p := congrArg v (AddCircle.coe_add_period e p)
  have hp : Function.Periodic (K (v ∘ q)) e := by
    intro p
    have hx : (fun t => (v ∘ q) ((p+e).1+t,(p+e).2)) =
        fun t => (v ∘ q) (p.1+t,p.2) := by
      funext t
      rw [← h (p.1+t,p.2)]
      change (v ∘ q) (p.1+e.1+t,p.2+e.2) = (v ∘ q) (p.1+t+e.1,p.2+e.2)
      rw [add_right_comm]
    have hy : (fun t => (v ∘ q) ((p+e).1,(p+e).2+t)) =
        fun t => (v ∘ q) (p.1,p.2+t) := by
      funext t
      rw [← h (p.1,p.2+t)]
      change (v ∘ q) (p.1+e.1,p.2+e.2+t) = (v ∘ q) (p.1+e.1,p.2+t+e.2)
      rw [add_right_comm]
    rw [K,lap,hx,hy,scale,h]
    rfl
  exact ⟨hp.lift,(funext hp.lift_coe).symm⟩

lemma fail (c : ℝ) : ¬ ∃ w : Cylinder → ℝ, scale (family c) = w ∘ q := by
  rintro ⟨w,hw⟩
  have a : scale (family c) ((0,1)+e) = scale (family c) (0,1) := by
    rw [hw,Function.comp_apply,Function.comp_apply]
    exact congrArg w (AddCircle.coe_add_period e (0,1))
  have h := Real.exp_injective a
  simp only [e,family,Prod.fst_add,Prod.snd_add] at h
  linarith
end
end OMA.S_mo_433699

open OMA.S_mo_433699

theorem OMA.solution : type_of% @OMA.S_mo_433699.main := by
  have hc : IsCoveringMap q := AddCircle.isCoveringMap_coe e
  have sur : Function.Surjective q := QuotientAddGroup.mk_surjective
  refine ⟨inferInstance,hc,sur,?_,?_,?_⟩
  · intro h
    have he := h (show q ((0,0)+e) = q (0,0) from AddCircle.coe_add_period e (0,0))
    have he' := congrArg Prod.fst he
    norm_num [e] at he'
  · intro m hm a b u hu eq
    have h := down u m a b eq
    let v : Cylinder → ℝ := h.lift
    have ev : v ∘ q = mean u m a b := funext h.lift_coe
    have hv := smooth u hu m a b
    refine ⟨v,(hc.isQuotientMap sur).continuous_iff.mpr ?_,?_,ev,definite v,descendK v,?_⟩
    · rw [ev]
      exact hv.continuous
    · rw [ev]
      exact hv
    · rw [ev]
      exact ⟨identityK u hu m a b,signs _ _ m hm (identityK u hu m a b)⟩
  · intro c
    refine ⟨by unfold family; fun_prop,?_,fail c,?_,?_⟩
    · intro p
      simp [family,turn]
      ring
    · intro p
      rw [K,exampleLap]
    · intro p
      simp [mean,family,turn]
