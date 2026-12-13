import OMAStatements.S_mo_220139

namespace OMA.S_mo_220139
noncomputable section
open scoped RealInnerProductSpace
open Submodule Set
variable {M H G : Type} [Group G] [MulAction G M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev hull (f : M → H) := (span ℝ (range f)).topologicalClosure

lemma agree {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → H) (L R : H →L[ℝ] F) (h : ∀ x, L (f x) = R (f x))
    (ho : ∀ y ∈ (hull f)ᗮ, L y = R y) (y : H) : L y = R y := by
  let S := hull f
  have : CompleteSpace S := (isClosed_topologicalClosure _).completeSpace_coe
  have he : ∀ z ∈ S, L z = R z := by
    have hs : span ℝ (range f) ≤ LinearMap.ker (L - R).toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact sub_eq_zero.mpr (h x)
    intro z hz
    have hz' := closure_minimal (t := {x | L x = R x})
      (s := (span ℝ (range f) : Set H))
      (fun w hw => sub_eq_zero.mp (hs hw)) (isClosed_eq L.continuous R.continuous) hz
    exact hz'
  have hp := he _ (S.starProjection_apply_mem y)
  have hq := ho _ (sub_starProjection_mem_orthogonal (K := S) y)
  rw [map_sub,map_sub,hp] at hq
  exact sub_left_inj.mp hq

lemma extendOne (f : M → H) (b : bounded G f) (g : G) :
    ∃ L : H →L[ℝ] H, (∀ x, L (f x) = f (g • x)) ∧ ∀ y ∈ (hull f)ᗮ, L y = y := by
  let S := hull f
  have : CompleteSpace S := (isClosed_topologicalClosure _).completeSpace_coe
  have m (x : M) : f x ∈ S := le_topologicalClosure _ (subset_span (mem_range_self x))
  let v (x : M) : S := ⟨f x,m x⟩
  let e := Finsupp.linearCombination ℝ v
  let A := Finsupp.linearCombination ℝ (fun x : M => f (g • x))
  have lift (a : M →₀ ℝ) : (e a : H) = Finsupp.linearCombination ℝ f a :=
    S.subtype.map_finsupp_linearCombination (g := v) a
  have hd : DenseRange e := by
    intro z
    rw [closure_subtype]
    have eq : (Subtype.val : S → H) '' range e = (span ℝ (range f) : Set H) := by
      rw [← Finsupp.range_linearCombination,← Set.range_comp]
      change range (Subtype.val ∘ e) = range (Finsupp.linearCombination ℝ f)
      rw [show (Subtype.val ∘ e) = Finsupp.linearCombination ℝ f from funext lift]
    rw [eq]
    exact z.property
  have bd : ∃ C : ℝ, ∀ a, ‖A a‖ ≤ C * ‖e a‖ := by
    obtain ⟨C,hC⟩ := b g
    refine ⟨C,fun a => ?_⟩
    change ‖A a‖ ≤ C * ‖(e a : H)‖
    rw [lift]
    exact hC a
  let T : S →L[ℝ] H := A.extendOfNorm e
  have hv (x) : T (v x) = f (g • x) := by
    simpa only [A,e,Finsupp.linearCombination_single,one_smul] using
      (LinearMap.extendOfNorm_eq hd bd (Finsupp.single x 1))
  refine ⟨T.comp S.orthogonalProjectionOnto + (ContinuousLinearMap.id ℝ H - S.starProjection),?_,?_⟩
  · intro x
    change T (S.orthogonalProjectionOnto (v x)) + ((v x : H) - S.starProjection (v x)) = _
    simp only [orthogonalProjectionOnto_mem_subspace_eq_self,starProjection_mem_subspace_eq_self,hv,sub_self,add_zero]
  · intro y hy
    have hp := orthogonalProjectionOnto_apply_of_mem_orthogonal hy
    change T (S.orthogonalProjectionOnto y) + (y - (S.orthogonalProjectionOnto y : H)) = y
    rw [hp,map_zero,Submodule.coe_zero,sub_zero,zero_add]
end
end OMA.S_mo_220139

namespace OMA.S_mo_220139
noncomputable section
open Submodule Set
variable {M H G : Type} [Group G] [MulAction G M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma criterion (f : M → H) : extendsAction G f ↔ bounded G f := by
  constructor
  · rintro ⟨ρ,_,_,h⟩ g
    refine ⟨‖ρ g‖,fun a => ?_⟩
    simpa only [Finsupp.sum,map_sum,map_smul,h] using (ρ g).le_opNorm (a.sum (fun x t => t • f x))
  · intro b
    choose ρ hp hq using fun g : G => extendOne f b g
    refine ⟨ρ,?_,?_,hp⟩
    · exact agree f _ (ContinuousLinearMap.id ℝ H) (by intro x; simp [hp]) (hq 1)
    · intro g h
      apply agree f _ ((ρ g).comp (ρ h))
      · intro x
        simp [hp,mul_smul]
      · intro x hx
        simp [hq _ x hx]
end
end OMA.S_mo_220139

namespace OMA.S_mo_220139
noncomputable section
open Submodule Set
open scoped RealInnerProductSpace
variable {M H G : Type} [Group G] [MulAction G M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma gramBound (f : M → H) (h : gram G f) : bounded G f := by
  intro g
  refine ⟨1,fun a => ?_⟩
  rw [one_mul]
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,h g]

lemma orthog (f : M → H) (L : H →L[ℝ] H) (g : G) (hp : ∀ x, L (f x) = f (g • x))
    (hq : ∀ y ∈ (hull f)ᗮ, L y = y) (h : gram G f) (u v : H) :
    ⟪L u, L v⟫ = ⟪u, v⟫ := by
  have m (x : M) : f x ∈ hull f := le_topologicalClosure _ (subset_span (mem_range_self x))
  have ext (x : H) (h1 : ∀ y, ⟪L x,L (f y)⟫ = ⟪x,f y⟫)
      (h2 : ∀ y ∈ (hull f)ᗮ, ⟪L x,L y⟫ = ⟪x,y⟫) (z : H) : ⟪L x,L z⟫ = ⟪x,z⟫ :=
    agree f ((innerSL ℝ (L x)).comp L) (innerSL ℝ x) h1 h2 z
  have eq (x y) : ⟪L (f x),L (f y)⟫ = ⟪f x,f y⟫ := by rw [hp,hp,h g]
  have e (x y) (hy : y ∈ (hull f)ᗮ) : ⟪L (f x),L y⟫ = ⟪f x,y⟫ := by
    rw [hp,hq y hy,inner_right_of_mem_orthogonal (m _) hy,inner_right_of_mem_orthogonal (m _) hy]
  refine ext u ?_ ?_ v
  · intro x
    rw [real_inner_comm,ext _ (eq x) (e x),real_inner_comm]
  · intro y hy
    rw [real_inner_comm,real_inner_comm y u]
    exact ext y (fun x => by rw [real_inner_comm,e x y hy,real_inner_comm])
      (fun w hw => by rw [hq y hy,hq w hw]) u
end
end OMA.S_mo_220139

namespace OMA.S_mo_220139
noncomputable section
open Submodule Set
open scoped RealInnerProductSpace
variable {M H G : Type} [Group G] [MulAction G M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace G] [TopologicalSpace M] [ContinuousSMul G M]

lemma strong (f : M → H) (hf : Continuous f) (ρ : G → H →L[ℝ] H)
    (hp : ∀ g x, ρ g (f x) = f (g • x))
    (hq : ∀ g y, y ∈ (hull f)ᗮ → ρ g y = y)
    (hi : ∀ g u v, ⟪ρ g u, ρ g v⟫ = ⟪u, v⟫) (y : H) :
    Continuous fun g => ρ g y := by
  let S := hull f
  have : CompleteSpace S := (isClosed_topologicalClosure _).completeSpace_coe
  let z := S.starProjection y
  have hz : z ∈ S := S.starProjection_apply_mem y
  have cont : Continuous fun g => ρ g z := by
    apply continuous_of_uniform_approx_of_continuous
    intro U hU
    obtain ⟨ε,ep,hu⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨w,hw,lt⟩ := Metric.mem_closure_iff.mp
      (show z ∈ closure (span ℝ (range f) : Set H) from hz) ε ep
    refine ⟨fun g => ρ g w,?_,?_⟩
    · rw [← Finsupp.range_linearCombination] at hw
      obtain ⟨a,rfl⟩ := hw
      simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hp]
      exact continuous_finsetSum _ fun i _ => continuous_const.smul (hf.comp (continuous_id.smul continuous_const))
    · intro g
      apply hu
      have e : ‖ρ g (z-w)‖ = ‖z-w‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hi]
      simpa only [dist_eq_norm_sub,← map_sub,e] using lt
  have eq : (fun g => ρ g y) = fun g => ρ g z + (y-z) := by
    funext g
    rw [← hq g (y-z) (sub_starProjection_mem_orthogonal (K:=S) y),← map_add,add_sub_cancel]
  rw [eq]
  exact cont.add continuous_const

lemma unitCriterion (f : M → H) (hf : Continuous f) :
    orthogonalAction G f ↔ gram G f := by
  constructor
  · rintro ⟨ρ,_,_,hp,hi,_⟩ g x y
    rw [← hp,← hp,hi]
  · intro h
    choose ρ hp hq using fun g : G => extendOne f (gramBound f h) g
    have hi g := orthog f (ρ g) g (hp g) (hq g) h
    refine ⟨ρ,?_,?_,hp,hi,strong f hf ρ hp hq hi⟩
    · exact agree f _ (ContinuousLinearMap.id ℝ H) (by intro x; simp [hp]) (hq 1)
    · intro g k
      apply agree f _ ((ρ g).comp (ρ k))
      · intro x
        simp [hp,mul_smul]
      · intro x hx
        simp [hq _ x hx]
end
end OMA.S_mo_220139

open OMA.S_mo_220139

theorem OMA.solution : type_of% @OMA.S_mo_220139.main := by
  intro M G H _ _ _ _ _
  refine ⟨fun f => criterion f,?_⟩
  intro E _ _ _ _ b
  constructor
  · exact exists_congr fun f => and_congr_right fun _ => criterion f
  · intro _ _
    exact exists_congr fun f => and_congr_right fun hf => unitCriterion f hf.1.continuous
