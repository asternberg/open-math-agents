import OMAStatements.S_mo_34586

namespace OMA.S_mo_34586
noncomputable section
open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace Classical
variable {E M D F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma localPositive (P : M → Mat F F) (hp : Continuous P)
    (hP : ∀ x v, P x (P x v) = P x v) (i : M) (f : M → Mat D F)
    (hf : ContinuousAt f i) (inj : Function.Injective (f i))
    (hr : LinearMap.range (f i).toLinearMap = LinearMap.range (P i).toLinearMap) :
    ∃ U : Set M, IsOpen U ∧ i ∈ U ∧
      ∀ x ∈ U, ∀ v : D, v ≠ 0 → 0 < ⟪f x v,P x (f i v)⟫ := by
  let e (z : M × D) := ⟪f z.1 z.2,P z.1 (f i z.2)⟫
  have h : {z | 0 < e z} ∈ 𝓝 i ×ˢ 𝓝ˢ (Metric.sphere (0:D) 1) := by
    apply (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall
    intro y hy
    rw [←nhds_prod_eq]
    have hfi : ContinuousAt (fun z : M × D => f z.1) (i,y) := hf.comp continuousAt_fst
    have cont : ContinuousAt e (i,y) := by
      unfold e
      exact (hfi.clm_apply continuousAt_snd).inner
        ((hp.continuousAt.comp continuousAt_fst).clm_apply ((f i).continuous.continuousAt.comp continuousAt_snd))
    have m : f i y ∈ LinearMap.range (P i).toLinearMap := hr ▸ LinearMap.mem_range_self _ _
    obtain ⟨w,hw⟩ := m
    change P i w = f i y at hw
    have fix : P i (f i y) = f i y := by rw [←hw,hP]
    have nz : y ≠ 0 := by
      intro eq; simp [eq] at hy
    have pos : 0 < e (i,y) := by
      change 0 < ⟪f i y,P i (f i y)⟫
      rw [fix,real_inner_self_pos]
      simpa using inj.ne nz
    exact cont (lt_mem_nhds pos)
  obtain ⟨u,hu,w,hw,huw⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨U,hU,uo,hi⟩ := mem_nhds_iff.mp hu
  refine ⟨U,uo,hi,?_⟩
  intro x hx v hv
  have hw' : Metric.sphere (0:D) 1 ⊆ w := subset_of_mem_nhdsSet hw
  have m : ‖v‖⁻¹ • v ∈ Metric.sphere (0:D) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have q : 0 < ⟪f x (‖v‖⁻¹ • v),P x (f i (‖v‖⁻¹ • v))⟫ := huw (show (x,_) ∈ u ×ˢ w from ⟨hU hx,hw' m⟩)
  rw [map_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right] at q
  have z := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right q z.le) z.le

lemma necessity (P : M → Mat F F) (hp : Continuous P)
    (hP : ∀ x v, P x (P x v) = P x v) (h : flat E D P) : test D P := by
  obtain ⟨U,g,f,ho,hg,hf,hb,he⟩ := h
  have small (i : M) := localPositive P hp hP i (f i)
    ((hf i).continuousOn.continuousAt ((ho i).1.mem_nhds (ho i).2))
    (hb i i (ho i).2).1 (hb i i (ho i).2).2
  choose V vo vi vh using small
  refine ⟨fun i => U i ∩ V i,g,fun i => f i i,
    fun i => ⟨(ho i).1.inter (vo i),(ho i).2,vi i⟩,
    ⟨fun i j x a b => hg.1 i j x a.1 b.1,fun i x a => hg.2.1 i x a.1,
      fun i j k x a b c => hg.2.2 i j k x a.1 b.1 c.1⟩,?_⟩
  intro i x hi v hv
  refine ⟨f i x v,?_⟩
  intro j hj
  have nz : g j i x v ≠ 0 := by
    intro eq
    have n := hg.2.2 i j i x hi.1 hj.1 hi.1 v
    rw [eq,map_zero,hg.2.1 i x hi.1] at n
    exact hv n.symm
  have p := vh j x hj.2 _ nz
  rwa [he i j x hi.1 hj.1] at p
end
end OMA.S_mo_34586

namespace OMA.S_mo_34586
noncomputable section
open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace Classical
variable {E M D F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ F]

lemma sufficient (P : M → Mat F F) (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Mat F F) ∞ P)
    (hP : ∀ x v, P x (P x v) = P x v)
    (hr : ∀ x, Module.finrank ℝ (LinearMap.range (P x).toLinearMap) = Module.finrank ℝ D)
    (h : test D P) : flat E D P := by
  obtain ⟨U,g,C,ho,coc,pos⟩ := h
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    isClosed_univ U (fun i => (ho i).1) (fun x _ => mem_iUnion.mpr ⟨x,(ho x).2⟩)
  let B (i j x : M) := (P x).comp ((C j).comp (g j i x))
  let f (i x : M) : Mat D F := ∑ᶠ j, ρ j x • B i j x
  have inn {j x} (hj : j ∈ ρ.finsupport x) : x ∈ U j :=
    hρ j (subset_tsupport _ ((ρ.mem_finsupport x).mp hj))
  have ev (i x : M) (v : D) :
      f i x v = ∑ j ∈ ρ.finsupport x, ρ j x • P x (C j (g j i x v)) := by
    unfold f
    rw [←ρ.sum_finsupport_smul_eq_finsum x (B i),sum_apply]
    rfl
  refine ⟨U,g,f,ho,coc,?_,?_,?_⟩
  · intro i x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply ρ.contMDiffAt_finsum (g:=B i)
    intro j hj
    have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Mat D D) ∞ (g j i) x :=
      (contMDiffAt_const (c:=g j i x)).congr_of_eventuallyEq (coc.1 i j x hx (hρ j hj))
    exact hp.contMDiffAt.clm_comp ((contMDiffAt_const (c:=C j)).clm_comp hc)
  · intro i x hx
    have inj : Function.Injective (f i x) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hne
      obtain ⟨y,hpos⟩ := pos i x hx v hne
      obtain ⟨j,hj⟩ := ρ.exists_pos_of_mem (mem_univ x)
      have pr : 0 < ⟪y, f i x v⟫ := by
        rw [ev,inner_sum]
        apply Finset.sum_pos
        · intro k hk
          have nz : ρ k x ≠ 0 := (ρ.mem_finsupport x).mp hk
          rw [real_inner_smul_right]
          exact mul_pos (lt_of_le_of_ne (ρ.nonneg k x) (Ne.symm nz)) (hpos k (inn hk))
        · exact ⟨j,(ρ.mem_finsupport x).mpr hj.ne'⟩
      simp [hv] at pr
    refine ⟨inj,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨f i x v,?_⟩
      change P x (f i x v) = f i x v
      rw [ev,map_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [map_smul,hP])
    · rw [hr,LinearMap.finrank_range_of_inj (show Function.Injective (f i x).toLinearMap from inj)]
  · intro i j x hi hj v
    rw [ev,ev]
    exact Finset.sum_congr rfl fun k hk => by rw [coc.2.2 i j k x hi hj (inn hk)]
end
end OMA.S_mo_34586
open OMA.S_mo_34586

theorem OMA.solution : type_of% @OMA.S_mo_34586.main := by
  intro E M D F _ _ _ _ _ _ _ _ _ _ _ _ _ _ P hp hP hr
  exact ⟨necessity P hp.continuous hP,sufficient P hp hP hr⟩
