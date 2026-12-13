import OMAStatements.S_mo_481476

namespace OMA.S_mo_481476
noncomputable section
open Set Topology Filter
open scoped ContDiff RealInnerProductSpace Classical
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : Set F} {P : F → Mat F F} {c : ℕ → F} {A : ℕ → Mat D F}

/- Joint perturbation in position and matrix. Adapted from the unit-sphere
   argument in @asternberg's MO 34586, https://github.com/lefttosolve2/open-math-agents/pull/286433 -/
lemma selectLabel (hp : ContinuousOn P M) (idp : ∀ x ∈ M, ∀ w, P x (P x w) = P x w)
    (dc : DenseRange c) (da : DenseRange A)
    {f : F → Mat D F} (hf : ContinuousOn f M) (h : frame M P f) (i : M) :
    ∃ l : Label, i.val ∈ area c l ∧ ∀ x ∈ M, x ∈ area c l →
      ∀ v : D, v ≠ 0 → 0 < ⟪f x v,P x (A l.2.2 v)⟫ := by
  let e (z : (M × Mat D F) × D) := ⟪f z.1.1 z.2, P z.1.1 (z.1.2 z.2)⟫
  have t : {z | 0 < e z} ∈ 𝓝 (i,f i) ×ˢ 𝓝ˢ (Metric.sphere (0:D) 1) := by
    apply (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall
    intro y hy
    rw [←nhds_prod_eq]
    have cont : Continuous e := by
      unfold e
      exact (((continuousOn_iff_continuous_domRestrict.mp hf).comp
        (continuous_fst.comp continuous_fst)).clm_apply continuous_snd).inner
        (((continuousOn_iff_continuous_domRestrict.mp hp).comp
        (continuous_fst.comp continuous_fst)).clm_apply
        ((continuous_snd.comp continuous_fst).clm_apply continuous_snd))
    obtain ⟨inj,hr⟩ := h i i.property
    have m : f i y ∈ LinearMap.range (P i).toLinearMap := hr ▸ LinearMap.mem_range_self _ _
    obtain ⟨w,hw⟩ := m
    change P i w = f i y at hw
    have fix : P i (f i y) = f i y := by rw [←hw,idp i i.property]
    have nz : y ≠ 0 := by
      intro eq; simp [eq] at hy
    have pos : 0 < e ((i,f i),y) := by
      change 0 < ⟪f i y,P i (f i y)⟫
      rw [fix,real_inner_self_pos]
      simpa using inj.ne nz
    exact cont.continuousAt (lt_mem_nhds pos)
  obtain ⟨u,hu,w,hw,huw⟩ := Filter.mem_prod_iff.mp t
  rw [nhds_prod_eq] at hu
  obtain ⟨b,hb,d,hd,hbd⟩ := Filter.mem_prod_iff.mp hu
  obtain ⟨δ,hdp,hs⟩ := Metric.mem_nhds_iff.mp hd
  obtain ⟨k,hk⟩ := da.exists_dist_lt (f i) hdp
  have ka : A k ∈ d := hs (by rwa [Metric.mem_ball,dist_comm])
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨j,hj⟩ := dc.exists_dist_lt i.val (show 0 < ε/2 by linarith)
  obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn (show ‖i.val-c j‖ ^ 2 < (ε/2)^2 by
    rw [←dist_eq_norm];exact pow_lt_pow_left₀ hj dist_nonneg (by decide))
  refine ⟨(j,r,k),hr1,?_⟩
  intro x hx ax v hv
  change ‖x - c j‖ ^ 2 < (r:ℝ) at ax
  have near : dist x (c j) < ε/2 := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - c j)]
  have xb : (⟨x,hx⟩ : M) ∈ b := by
    apply hball
    change dist x i.val < ε
    linarith [dist_triangle_right x i.val (c j)]
  have hw' : Metric.sphere (0:D) 1 ⊆ w := subset_of_mem_nhdsSet hw
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere (0:D) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have q : 0 < ⟪f x (‖v‖⁻¹ • v),P x (A k (‖v‖⁻¹ • v))⟫ :=
    huw (show ((⟨x,hx⟩,A k),_) ∈ u ×ˢ w from ⟨hbd ⟨xb,ka⟩,hw' m⟩)
  rw [map_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right] at q
  have z := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right q z.le) z.le

lemma findCode (hc : IsCompact M) (hp : ContinuousOn P M)
    (idp : ∀ x ∈ M, ∀ w, P x (P x w) = P x w)
    (dc : DenseRange c) (da : DenseRange A)
    {f : F → Mat D F} (hf : ContinuousOn f M) (h : frame M P f) :
    ∃ s, test M P c A s := by
  choose l center pos using selectLabel hp idp dc da hf h
  have op (i : M) : IsOpen (area c (l i)) :=
    isOpen_lt (by fun_prop) continuous_const
  have cover : M ⊆ ⋃ i : M, area c (l i) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover _ op cover
  refine ⟨t.image l, fun x hx => ⟨?_,fun v hv => ⟨f x v,?_⟩⟩⟩
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨l i,Finset.mem_image_of_mem _ hi,hi'⟩
  · intro j hj ax
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact pos i x hx ax v hv
end
end OMA.S_mo_481476

namespace OMA.S_mo_481476
noncomputable section
open Set Topology Filter
open scoped ContDiff RealInnerProductSpace Classical
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M : Set F} {P : F → Mat F F} {c : ℕ → F} {A : ℕ → Mat D F}
lemma build (hp : ContDiffOn ℝ ∞ P M) (idp : ∀ x ∈ M, ∀ w, P x (P x w) = P x w)
    (hr : ∀ x ∈ M, Module.finrank ℝ (LinearMap.range (P x).toLinearMap) = Module.finrank ℝ D)
    {s : Finset Label} (t : test M P c A s) :
    ContDiffOn ℝ ∞ (formula P c A s) M ∧ frame M P (formula P c A s) := by
  constructor
  · unfold formula
    apply ContDiffOn.sum
    intro i _
    have b : ContDiff ℝ ∞ (weight c i) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub
        ((contDiff_id.sub (contDiff_const (c:=c i.1))).norm_sq ℝ))
    exact b.contDiffOn.smul (hp.clm_comp contDiffOn_const)
  intro x hx
  obtain ⟨⟨j,hj,ax⟩,pos⟩ := t x hx
  have ev (v : D) : formula P c A s x v = ∑ i ∈ s, weight c i x • P x (A i.2.2 v) := by
    unfold formula
    rw [sum_apply]
    rfl
  have inj : Function.Injective (formula P c A s x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    obtain ⟨y,hy⟩ := pos v hn
    have z : 0 < ⟪y,formula P c A s x v⟫ := by
      rw [ev,inner_sum]
      apply Finset.sum_pos'
      · intro i hi
        rw [real_inner_smul_right]
        by_cases h : x ∈ area c i
        · exact mul_nonneg (expNegInvGlue.nonneg _) (hy i hi h).le
        · have e : weight c i x = 0 :=
            expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))
          simp [e]
      · refine ⟨j,hj,?_⟩
        rw [real_inner_smul_right]
        exact mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr ax)) (hy j hj ax)
    simp [hv] at z
  refine ⟨inj,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩
    refine ⟨formula P c A s x v,?_⟩
    change P x (formula P c A s x v) = formula P c A s x v
    rw [ev,map_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [map_smul,idp x hx]
  · rw [hr x hx,LinearMap.finrank_range_of_inj
      (show Function.Injective (formula P c A s x).toLinearMap from inj)]
end
end OMA.S_mo_481476
open OMA.S_mo_481476
theorem OMA.solution : type_of% @OMA.S_mo_481476.main := by
  intro D F _ _ _ _ _ _ M P c A hc hp idp hr dc da
  refine ⟨?_,fun _ t => build hp idp hr t⟩
  rintro ⟨f,hf,h⟩
  exact findCode hc hp.continuousOn idp dc da hf h
