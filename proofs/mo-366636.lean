import OMAStatements.S_mo_366636

namespace OMA.S_mo_366636
noncomputable section
open Filter Real Topology
variable {r s μ : ℝ}

lemma up (μ r : ℝ) : 0 < U μ r := exp_pos _
lemma plus (μ r : ℝ) (hs : 0 ≤ s) : 0 < U μ r + s := add_pos_of_pos_of_nonneg (up _ _) hs

lemma du (μ : ℝ) (hr : 0 < 1+r) : HasDerivAt (U μ) (μ*U μ r/(1+r)) r := by
  have h := ((((hasDerivAt_id' r).const_add (1:ℝ)).log hr.ne').const_mul μ).exp
  convert! h using 1
  unfold U
  ring

lemma pr (μ : ℝ) (hr : 0 < 1+r) (hs : 0 ≤ s) :
    deriv (fun x => P μ x s) r = (μ*U μ r/(1+r))/(U μ r+s) :=
  (((du μ hr).add_const s).log (plus μ r hs).ne').deriv

lemma ps (μ r : ℝ) (hs : 0 < U μ r+s) :
    deriv (P μ r) s = 1/(U μ r+s) :=
  (((hasDerivAt_id' s).const_add (U μ r)).log hs.ne').deriv

lemma coeffY (μ r : ℝ) (hs : 0 ≤ s) :
    gy (P μ) r s = U μ r / (U μ r+s)^2 := by
  have hn := plus μ r hs
  have he : deriv (P μ r) =ᶠ[𝓝 s] fun x => 1/(U μ r+x) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hn] with x hx
    exact ps μ r hx
  have d := (hasDerivAt_const s (1:ℝ)).fun_div ((hasDerivAt_id' s).const_add (U μ r)) hn.ne'
  rw [gy,ps μ r hn,he.deriv_eq,d.deriv]
  field_simp
  ring

lemma coeffMix (μ : ℝ) (hr : 0 < 1+r) (hs : 0 ≤ s) :
    cross (P μ) r s = -(μ*U μ r/(1+r))/(U μ r+s)^2 := by
  have he : (fun x => deriv (P μ x) s) = fun x => 1/(U μ x+s) :=
    funext fun x => ps μ x (plus _ _ hs)
  have d := (hasDerivAt_const r (1:ℝ)).fun_div ((du μ hr).add_const s) (plus _ _ hs).ne'
  rw [cross,he,d.deriv]
  ring

lemma coeffX (μ : ℝ) (hr : 0 < 1+r) (hs : 0 ≤ s) :
    gx (P μ) r s = μ * U μ r * (U μ r + s * (1+μ*r)) / ((1+r)^2*(U μ r+s)^2) := by
  have he : deriv (fun x => P μ x s) =ᶠ[𝓝 r] fun x =>
      (μ*U μ x/(1+x))/(U μ x+s) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hr] with x hx
    exact pr μ hx hs
  have h := du μ hr
  have hn := plus μ r hs
  have d := ((h.const_mul μ).fun_div ((hasDerivAt_id' r).const_add 1) hr.ne').fun_div
    (h.add_const s) hn.ne'
  rw [gx,pr μ hr hs,he.deriv_eq,d.deriv]
  field_simp
  ring

lemma volume (μ : ℝ) (hr : 0 < 1+r) (hs : 0 ≤ s) :
    det (P μ) r s = μ * (U μ r)^2 / ((1+r)^2*(U μ r+s)^3) := by
  have hn := plus μ r hs
  rw [det,coeffX μ hr hs,coeffY _ _ hs,coeffMix μ hr hs]
  field_simp
  ring
end
end OMA.S_mo_366636

namespace OMA.S_mo_366636
noncomputable section
open Filter Real Topology
variable {r s μ : ℝ}

@[simp] lemma U0 (μ : ℝ) : U μ 0 = 1 := by simp [U]

lemma axisX (μ : ℝ) (hs : 0 ≤ s) : gx (P μ) 0 s = μ/(1+s) := by
  rw [gx,pr μ (by norm_num) hs]
  simp
lemma axisY (μ : ℝ) (hs : 0 ≤ s) : gy (P μ) 0 s = 1/(1+s)^2 := by
  rw [coeffY μ 0 hs,U0]

lemma axisR (hm : 0 < μ) (hs : 0 ≤ s) :
    gx (logdet (P μ)) 0 s = 2*μ - 2 - 3*(μ/(1+s)) := by
  have hn : 0 < 1+s := by positivity
  have he : (fun r => logdet (P μ) r s) =ᶠ[𝓝 (0:ℝ)]
      (fun r => log (μ * (U μ r)^2 / ((1+r)^2*(U μ r+s)^3))) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with r hr
    rw [logdet,volume μ (by linarith) hs]
  have h := du μ (r := 0) (by norm_num)
  have can := ((h.pow 2).const_mul μ).div
    ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul ((h.add_const s).pow 3))
    (by simp only [Pi.mul_apply,Pi.pow_apply,U0]; positivity)
  have logd := can.log (by simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,U0]; positivity)
  rw [gx,he.deriv_eq,zero_mul,add_zero]
  erw [logd.deriv]
  norm_num [U0]
  field_simp
  ring

def point (t : ℝ) : V := (0,t)
def vertical : V := (0,1)
def horiz : V := (1,0)

lemma formX (f : Potential) (t a : ℝ) :
    form f (point t) ((a:ℂ) • horiz) = gx f 0 (t^2) * a^2 := by
  simp [form,point,horiz,Complex.norm_real,sq_abs]

lemma lengthY (μ t : ℝ) :
    Real.sqrt (form (P μ) (0 + t • vertical) vertical) = 1/(1+t^2) := by
  have h : 0 < 1 + t^2 := by positivity
  have e : form (P μ) (0 + t • vertical) vertical = (1/(1+t^2))^2 := by
    simp [form,vertical,Complex.norm_real,sq_abs,axisY _ (sq_nonneg t)]
  rw [e,Real.sqrt_sq (by positivity)]

lemma reach {X : Type} [MetricSpace X] [CompleteSpace X] (i : V → X)
    (l : lengthBound (P μ) i) :
    ∃ z : X, Tendsto (fun n : ℕ => i (point n)) atTop (𝓝 z) := by
  have e (a b : ℝ) (hab : a ≤ b) : dist (i (point a)) (i (point b)) ≤ arctan b - arctan a := by
    have h := l 0 vertical a b hab
    rw [show (fun t => Real.sqrt (form (P μ) (0 + t • vertical) vertical)) =
      (fun t => 1/(1+t^2)) from funext (lengthY μ),integral_one_div_one_add_sq] at h
    simpa [point,vertical] using h
  have dom (a b : ℝ) : dist (i (point a)) (i (point b)) ≤ dist (arctan a) (arctan b) := by
    rcases le_total a b with h|h
    · rw [dist_comm (arctan a),Real.dist_eq]
      exact (e _ _ h).trans (le_abs_self _)
    · rw [dist_comm (i _),Real.dist_eq]
      exact (e _ _ h).trans (le_abs_self _)
  have seq : CauchySeq (fun n : ℕ => arctan n) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp tendsto_natCast_atTop_atTop).cauchySeq
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp seq ε hε
  exact ⟨N,fun m hm n hn => (dom m n).trans_lt (hN m hm n hn)⟩
end
end OMA.S_mo_366636

open OMA.S_mo_366636 Set Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_366636.main := by
  intro μ hm X _ _ i l f
  obtain ⟨p,hp⟩ := reach i l
  obtain ⟨O,g,R,hO,po,hg,hR,pg,H⟩ := f p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.eventually (hO.mem_nhds po))
  let t (n : ℕ) := ((n+N : ℕ):ℝ)
  have ht : Tendsto t atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
  let x (n : ℕ) := i (point (t n))
  have xo (n) : x n ∈ O := hN (n+N) (by omega)
  have hx : Tendsto x atTop (𝓝 p) := hp.comp (tendsto_add_atTop_nat N)
  let b (n : ℕ) := μ/(1+(t n)^2)
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))
  have one (n : ℕ) : ∃ d ∈ Metric.sphere (0:V) 1,
      R (x n,d) * b n = g (x n,d) * (2-2*μ+3*b n) := by
    obtain ⟨A,hA⟩ := H (point (t n)) (xo n)
    have ne : A horiz ≠ 0 := by simpa only [map_zero] using A.injective.ne (show horiz ≠ 0 by simp [horiz])
    let a := ‖A horiz‖⁻¹
    let v := (a:ℂ) • horiz
    refine ⟨A v,?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right]
      change ‖A ((a:ℂ) • horiz)‖ = 1
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
        (show 0<a from inv_pos.mpr (norm_pos_iff.mpr ne))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)
    · change R (i (point (t n)),A v) * b n =
        g (i (point (t n)),A v) * (2-2*μ+3*b n)
      rw [(hA v).1,(hA v).2]
      unfold v
      rw [formX,formX,axisX _ (sq_nonneg _),axisR hm (sq_nonneg _)]
      unfold b
      ring
  choose d hd eq using one
  obtain ⟨w,hw,φ,hφ,hlim⟩ := (isCompact_sphere (0:V) 1).tendsto_subseq hd
  have wn : w ≠ 0 := by
    rw [Metric.mem_sphere,dist_zero_right] at hw
    exact norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have htend : Tendsto (fun n => (x (φ n),d (φ n))) atTop
      (𝓝[O ×ˢ (univ : Set V)] (p,w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hx.comp hφ.tendsto_atTop).prodMk_nhds hlim,
      Eventually.of_forall (fun n => ⟨xo _,mem_univ _⟩)⟩
  have hr := (hR (p,w) ⟨po,mem_univ _⟩).tendsto.comp htend
  have hG := (hg (p,w) ⟨po,mem_univ _⟩).tendsto.comp htend
  have hB := hb.comp hφ.tendsto_atTop
  have zero : R (p,w) * 0 = g (p,w) * (2-2*μ+3*(0:ℝ)) :=
    tendsto_nhds_unique (hr.mul hB)
      ((hG.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hB))).congr'
        (Eventually.of_forall fun n => (eq (φ n)).symm))
  rw [mul_zero,eq_comm,mul_eq_zero] at zero
  have hz := zero.resolve_left (pg p po w wn).ne'
  linarith
