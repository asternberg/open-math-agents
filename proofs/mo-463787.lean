import OMAStatements.S_mo_463787

namespace OMA.S_mo_463787
noncomputable section
open Filter Topology
variable {E V B W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedRing B] [NormedAlgebra ℝ B]

lemma along (f : E → W) (v : E) (t : ℝ) (hf : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f (t • v) v) t := by
  have h : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  exact hf.hasFDerivAt.comp_hasDerivAt t h

lemma start (f : E → W) (v : E) (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f 0 v) 0 := by
  simpa only [zero_smul] using along f v 0 (by simpa only [zero_smul])

lemma first (f : E → W) (h : ContDiffAt ℝ 2 f 0) (v w : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (s • v) w) (fderiv ℝ (fderiv ℝ f) 0 v w) 0 := by
  have df : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := h.fderiv_right (by norm_num)
  simpa only [map_zero,zero_add,add_zero] using
    (start _ v (df.differentiableAt (by simp))).clm_apply (hasDerivAt_const (0:ℝ) w)

lemma matchRight {f g : ℝ → W} {x y : W} (hf : HasDerivAt f x 0)
    (hg : HasDerivAt g y 0) (h : f =ᶠ[𝓝[≥] 0] g) : f 0 = g 0 ∧ x = y := by
  have e := h.eq_of_nhdsWithin Set.self_mem_Ici
  have hg' := hg.hasDerivWithinAt.congr_of_eventuallyEq h e
  exact ⟨e,(hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hg'.derivWithin (uniqueDiffWithinAt_Ici _))⟩

variable {A : V → V →L[ℝ] B} {ψ : E × ℝ → V} {P : E × ℝ → B}

lemma radial (ha : ContDiffAt ℝ 1 A 0)
    (hr : ∀ u : V, ∀ᶠ t : ℝ in 𝓝[≥] 0, A (t • u) u = 0) :
    A 0 = 0 ∧ ∀ v, fderiv ℝ A 0 v v = 0 := by
  have e (v : V) : A 0 v = 0 ∧ fderiv ℝ A 0 v v = 0 := by
    have d := (start _ v (ha.differentiableAt (by simp))).clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa using matchRight d (hasDerivAt_const (0:ℝ) (0:B)) (hr v)
  exact ⟨ContinuousLinearMap.ext fun v => (e v).1,fun v => (e v).2⟩

lemma ode (ha : ContDiffAt ℝ 1 A 0) (hf : ContDiffAt ℝ 2 ψ 0)
    (hp : ContDiffAt ℝ 2 P 0) (e : ψ 0 = 0) (p : P 0 = 1) (az : A 0 = 0)
    (v w : E × ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝[≥] 0, transport A ψ P (t • v) w) :
    fderiv ℝ P 0 w = 0 ∧
    fderiv ℝ (fderiv ℝ P) 0 v w = fderiv ℝ A 0 (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := by
  have d := start _ v (hf.differentiableAt (by norm_num))
  have a := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) d (by simp [e])
  have c := a.clm_apply (first ψ hf v w)
  have m := (start _ v (hp.differentiableAt (by norm_num))).mul c
  simpa [Function.comp_def,e,p,az] using matchRight (first P hp v w) m h

lemma along2 (hp : ContDiffAt ℝ 2 P 0) (v : E × ℝ) :
    deriv (deriv (fun t : ℝ => P (t • v))) 0 = fderiv ℝ (fderiv ℝ P) 0 v v := by
  have he : deriv (fun t : ℝ => P (t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ P (t • v) v := by
    have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).continuousAt.tendsto
    filter_upwards [h.eventually (hp.eventually (by norm_num))] with t ht
    exact (along _ _ _ (ht.differentiableAt (by norm_num))).deriv
  exact he.deriv_eq.trans (first P hp v v).deriv
end
end OMA.S_mo_463787

namespace OMA.S_mo_463787
noncomputable section
open Filter Topology Asymptotics
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma expand {f : ℝ → B} {b c : B} (hf : ContDiffAt ℝ 2 f 0) (h : f 0 = b)
    (d : deriv f 0 = 0) (e : deriv (deriv f) 0 = c) :
    (fun t => f t - (b + ((2:ℝ)⁻¹ * t^2) • c)) =o[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  let s := Metric.ball (0:ℝ) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hz : (0:ℝ) ∈ s := Metric.mem_ball_self hr
  have hc : ContDiffOn ℝ (↑(2:ℕ)) f s := by
    norm_num
    exact fun x hx => (show ContDiffAt ℝ 2 f x from hb hx).contDiffWithinAt
  have est := taylor_isLittleO (s:=s) (convex_ball _ r) hz hc
  have it (n : ℕ) : iteratedDerivWithin n f s 0 = (deriv^[n] f) 0 :=
    iteratedDerivWithin_of_isOpen_eq_iterate hs hz
  have k : ∀ t, taylorWithinEval f 2 s 0 t = b + ((2:ℝ)⁻¹ * t^2) • c := by
    intro t
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,it,it]
    norm_num [h,d,e,Function.iterate_succ_apply']
  simpa only [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hz),k,sub_zero] using est
end
end OMA.S_mo_463787

open OMA.S_mo_463787
theorem OMA.solution : type_of% @OMA.S_mo_463787.main := by
  intro E V B _ _ _ _ _ _ A ψ P ha hf hp e p hr hh hv
  obtain ⟨az,diag⟩ := radial ha hr
  have skew (u v : V) : fderiv ℝ A 0 u v + fderiv ℝ A 0 v u = 0 := by
    have h := diag (u+v)
    rw [add_comm]
    simpa only [map_add,add_apply,diag,zero_add,add_zero] using h
  have tr := ode ha hf hp e p az
  have zero : fderiv ℝ P 0 = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨z,a⟩
    have x := (tr _ _ (hh z)).1
    have y := (tr _ _ (hv 0 0 le_rfl a)).1
    rw [show (z,a) = (z,0) + ((0,a) : E × ℝ) by simp,map_add,x,y,add_zero]
    rfl
  refine ⟨zero,?_⟩
  intro z a h
  let u : E × ℝ := (z,0)
  let v : E × ℝ := (0,a)
  let D := fderiv ℝ ψ 0
  let Q := fderiv ℝ (fderiv ℝ P) 0
  have uu : Q u u = 0 := (tr u u (hh z)).2.trans (diag _)
  have vv : Q v v = 0 := (tr v v (hv 0 a h a)).2.trans (diag _)
  have uv : Q u v = fderiv ℝ A 0 (D u) (D v) := (tr u v (hv z 0 le_rfl a)).2
  have vu : Q v u = Q u v := (hp.isSymmSndFDerivAt (by simp)).eq _ _
  have full : Q (z,a) (z,a) = curvature A (D u) (D v) := by
    have neg := eq_neg_of_add_eq_zero_left (skew (D v) (D u))
    rw [show (z,a) = u+v by simp [u,v]]
    simp only [map_add,add_apply,uu,vv,vu,uv,curvature,az,neg]
    simp
  have eq : deriv (fun t : ℝ => P (t • (z,a))) 0 = 0 := by
    rw [(start P (z,a) (hp.differentiableAt (by norm_num))).deriv,zero]
    rfl
  have dd := (along2 hp (z,a)).trans full
  refine ⟨full,eq,dd,expand ?_ (by simp [p]) eq dd⟩
  have hP : ContDiffAt ℝ 2 P ((0:ℝ) • (z,a)) := by simpa only [zero_smul]
  exact hP.comp (0:ℝ) (contDiffAt_id.smul contDiffAt_const)
