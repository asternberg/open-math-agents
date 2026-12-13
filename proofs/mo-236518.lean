import OMAStatements.S_mo_236518

namespace OMA.S_mo_236518
noncomputable section
open Set Filter Topology Real Polynomial
open scoped ContDiff
lemma smoothB : ContDiff ℝ ∞ B := expNegInvGlue.contDiff.comp Real.contDiff_sin
lemma smoothC : ContDiff ℝ ∞ coeff := by
  have s := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp smoothB).2).2
  have h : ContDiff ℝ ∞ (fun x : ℝ => ((sin x)⁻¹ ^ 4 * B x) * (cos x)^2) := by
    have h₁ : ContDiff ℝ ∞ (fun x : ℝ => ((sin x)⁻¹ ^ 4 * B x)) := by
      have t := (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n:=⊤) (X ^ 4)).comp Real.contDiff_sin
      change ContDiff ℝ ∞ (fun x => Polynomial.eval (sin x)⁻¹ (X ^ 4) * B x) at t
      convert t using 1
      ext x
      rw [Polynomial.eval_pow,Polynomial.eval_X]
    exact h₁.mul (Real.contDiff_cos.pow 2)
  convert (smoothB.sub (contDiff_const (c:=(2:ℝ)) |>.mul s)).sub
    (contDiff_const (c:=(2:ℝ)) |>.mul h) using 1
  ext x
  simp only [coeff,G]
  ring
lemma dB (x : ℝ) : deriv B x = G x * B x := by
  have h : HasDerivAt expNegInvGlue ((sin x)⁻¹ ^ 2 * B x) (sin x) := by
    simpa [B] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (sin x)
  rw [show B = expNegInvGlue ∘ Real.sin from rfl,(h.comp x (Real.hasDerivAt_sin x)).deriv]
  simp only [G,B,Function.comp_apply]
  ring

def special (a : ℝ) : Field := fun p => a^2 * (B p.1)^2
lemma d2 (a x : ℝ) :
    deriv (deriv (fun z => a^2 * B z^2)) x =
      a^2 * 2 * ((deriv B x)^2 + B x * deriv (deriv B) x) := by
  obtain ⟨b,h⟩ := contDiff_infty_iff_deriv.mp smoothB
  have bd := (contDiff_infty_iff_deriv.mp h).1
  have first : deriv (fun z => a^2 * B z^2) = fun z => (a^2*2) * (B z * deriv B z) := by
    ext z
    rw [((b z).hasDerivAt.fun_pow 2 |>.const_mul (a^2)).deriv]
    ring
  rw [first,(((b x).hasDerivAt.fun_mul (bd x).hasDerivAt).const_mul (a^2*2)).deriv]
  ring
lemma witness (e : Bool) {a : ℝ} (ha : 0 < a) : solves e a (special a) := by
  refine ⟨contDiff_const.mul ((smoothB.comp contDiff_fst).pow 2),?_,?_,?_⟩
  · intro t x
    simp only [special,B,sin_add_two_pi]
  · intro x t
    rfl
  · intro x t
    have eq : √|a^2 * (B x)^2| = a * B x := by
      rw [←mul_pow,abs_of_nonneg (sq_nonneg _),sqrt_sq_eq_abs,
          abs_of_nonneg (mul_nonneg ha.le (show 0 ≤ B x from expNegInvGlue.nonneg _))]
    have dd : deriv (fun _ : ℝ => a ^ 2 * B x ^ 2) = 0 := funext fun _ => deriv_const _ _
    cases e <;> simp only [op,special,d2,eq,dd,deriv_zero,Pi.zero_apply,if_true,
      Bool.false_eq_true,if_false,coeff,dB x] <;> ring
end
end OMA.S_mo_236518

namespace OMA.S_mo_236518
noncomputable section
open Set Filter Topology Real
open scoped ContDiff

lemma second {f : ℝ → ℝ} {x : ℝ} (s : ContDiff ℝ ∞ f) (m : ∀ z, f z ≤ f x) :
    deriv (deriv f) x ≤ 0 := by
  have hx : IsLocalMax f x := Eventually.of_forall m
  obtain ⟨d,h⟩ := contDiff_infty_iff_deriv.mp s
  have dd := (contDiff_infty_iff_deriv.mp h).1 x
  by_contra! pos
  have e := dd.hasDerivAt.tendsto_slope.eventually (lt_mem_nhds pos)
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhdsWithin_iff.mp e
  obtain ⟨y,hy,hdy⟩ := exists_deriv_eq_slope f (show x < x + ε by linarith)
    s.continuous.continuousOn d.differentiableOn
  have ball : dist y x < ε := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)];linarith [hy.2]
  have ps : 0 < slope (deriv f) x y := hb ⟨ball,hy.1.ne'⟩
  rw [slope_def_field,hx.deriv_eq_zero,sub_zero] at ps
  have pp : 0 < deriv f y := by
    by_contra! hn
    exact (div_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hy.1.le)).not_gt ps
  rw [hdy] at pp
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m _)) (by linarith))) pp

lemma top {u : Field} {e : Bool} (h : solves e 0 u) (p : ℝ × ℝ) : u p ≤ 0 := by
  obtain ⟨s,px,pt,eq⟩ := h
  have hp : 0 < 2*π := by positivity
  let K := Icc (0:ℝ) (0 + 2*π)
  have hk : IsCompact K := isCompact_Icc
  have ne : K.Nonempty := ⟨0,by simp [K,hp.le]⟩
  obtain ⟨⟨x,t⟩,_,ma⟩ := (hk.prod hk).exists_isMaxOn (ne.prod ne) s.continuous.continuousOn
  have mx (z : ℝ × ℝ) : u z ≤ u (x,t) := by
    obtain ⟨i,hi,_⟩ := existsUnique_add_zsmul_mem_Ico hp z.1 0
    obtain ⟨j,hj,_⟩ := existsUnique_add_zsmul_mem_Ico hp z.2 0
    have nz := ma (show (z.1+i • (2*π),z.2+j • (2*π)) ∈ K ×ˢ K from
      ⟨Ico_subset_Icc_self hi,Ico_subset_Icc_self hj⟩)
    exact le_trans (le_of_eq ((px z.2).zsmul i z.1).symm)
      (le_trans (le_of_eq ((pt _).zsmul j z.2).symm) nz)
  apply (mx p).trans
  have b := second (f:=fun z => u (z,t)) (x:=x) (s.comp (contDiff_id.prodMk contDiff_const))
    (fun z => mx (z,t))
  have c := second (f:=fun z => u (x,z)) (x:=t) (s.comp (contDiff_const.prodMk contDiff_id))
    (fun z => mx (x,z))
  have d : IsLocalMax (fun z => u (x,z)) t := Eventually.of_forall fun z => mx (x,z)
  have q := eq x t
  cases e <;> simp only [op, if_true, Bool.false_eq_true, if_false,zero_mul] at q <;>
    linarith [d.deriv_eq_zero]

lemma zero_only {u : Field} {e : Bool} (h : solves e 0 u) : u = 0 := by
  have neg2 (f : ℝ → ℝ) (x : ℝ) : deriv (deriv (fun y => -f y)) x = -deriv (deriv f) x := by
    rw [show deriv (fun y => -f y) = fun y => -deriv f y from funext fun _ => deriv.fun_neg,deriv.fun_neg]
  have hneg : solves e 0 (-u) := by
    refine ⟨h.1.neg,fun t x => congrArg Neg.neg (h.2.1 t x),
      fun x t => congrArg Neg.neg (h.2.2.1 x t),fun x t => ?_⟩
    have q := h.2.2.2 x t
    cases e <;> simp only [op, if_true,Bool.false_eq_true,if_false,zero_mul,Pi.neg_apply,
      neg2,deriv.fun_neg] at * <;> linarith
  ext p
  exact le_antisymm (top h p) (neg_nonpos.mp (top hneg p))
end
end OMA.S_mo_236518

namespace OMA.S_mo_236518
noncomputable section
open Set Filter Topology Real
open scoped ContDiff

lemma zeroSol (e : Bool) (a : ℝ) : solves e a 0 := by
  refine ⟨contDiff_const,fun _ _ => rfl,fun _ _ => rfl,fun x t => ?_⟩
  cases e <;> simp [op,deriv_const']

lemma exactU (e strong : Bool) (a : ℝ) (ha : 0 ≤ a) : ucp e strong a ↔ a = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := lt_of_le_of_ne ha (Ne.symm hn)
    have agree : special a =ᶠ[𝓝 ((-(π/2),0) : ℝ × ℝ)] (0 : Field) := by
      have ct : Continuous (fun p : ℝ × ℝ => sin p.1) := continuous_sin.comp continuous_fst
      have ns : sin (-(π/2)) < 0 := by simp
      filter_upwards [ct.continuousAt.eventually (gt_mem_nhds ns)] with p hneg
      simp only [special,B,expNegInvGlue.zero_of_nonpos (le_of_lt hneg),zero_pow (by decide : 2 ≠ 0),
        mul_zero,Pi.zero_apply]
    have he : same strong (special a) 0 := by
      refine ⟨(-(π/2),0),?_⟩
      cases strong
      · exact agree
      · exact fun n => (agree.iteratedFDeriv ℝ n).eq_of_nhds
    have eq := congrFun (h _ _ (witness e hp) (zeroSol e a) he) (π/2,0)
    have pos : 0 < B (π/2) := expNegInvGlue.pos_of_pos (by simp)
    exact (mul_pos (pow_pos hp 2) (pow_pos pos 2)).ne' eq
  · rintro rfl u v hu hv _
    exact (zero_only hu).trans (zero_only hv).symm

lemma impossible {T : ℝ → Prop} (h : ∀ a, 0 ≤ a → (T a ↔ a = 0)) :
    ¬ ∃ d, decision T d := by
  rintro ⟨d,correct,halt⟩
  have n0 : name 0 0 := by
    intro k
    simp only [Pi.zero_apply,Rat.cast_zero,sub_zero,abs_zero]
    positivity
  obtain ⟨N,st⟩ := halt 0 le_rfl 0 n0
  let b : ℚ := 1 / (N+1 : ℚ)
  let r : ℕ → ℚ := fun k => if k ≤ N then 0 else b
  have bp : 0 < (b:ℝ) := by unfold b;positivity
  have nr : name r (b:ℝ) := by
    intro k
    by_cases hk : k ≤ N
    · simp only [r,if_pos hk,Rat.cast_zero,zero_sub,abs_neg,abs_of_pos bp]
      unfold b
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    · simp only [r,if_neg hk,sub_self,abs_zero]
      positivity
  have dz := (correct 0 le_rfl 0 n0).mpr ((h 0 le_rfl).mpr rfl)
  have dr := (st _ bp.le r nr (fun k hk => if_pos hk)).mpr dz
  exact bp.ne' ((h _ bp.le).mp ((correct _ bp.le r nr).mp dr))
end
end OMA.S_mo_236518
open OMA.S_mo_236518
theorem OMA.solution : type_of% @OMA.S_mo_236518.main :=
  ⟨smoothC,fun e strong => ⟨exactU e strong,impossible (exactU e strong)⟩⟩
