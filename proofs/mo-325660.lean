import OMAStatements.S_mo_325660

namespace OMA.S_mo_325660
noncomputable section
open Set
lemma paths {X : Type} {w : X → X → ℝ} :
    (∀ x c, Walk w x x c → 0 ≤ c) ↔ ∃ f : X → ℝ, ∀ x y, f y - f x ≤ w x y := by
  constructor
  · intro h
    by_cases ne : Nonempty X
    · obtain ⟨b⟩ := ne
      let S (x : X) : Set ℝ := {c | Walk w b x c}
      have hn (x : X) : (S x).Nonempty := ⟨_,Walk.step Walk.nil⟩
      have hb (x : X) : BddBelow (S x) := by
        refine ⟨-w x b,?_⟩
        intro c hc
        exact neg_le_iff_add_nonneg.mpr (h b _ (Walk.step hc))
      refine ⟨fun x => sInf (S x), fun x y => ?_⟩
      suffices sInf (S y) - w x y ≤ sInf (S x) by linarith
      refine le_csInf (hn x) fun c hc => sub_le_iff_le_add.mpr ?_
      exact csInf_le (hb y) (Walk.step hc)
    · exact ⟨0,fun x => (ne ⟨x⟩).elim⟩
  · rintro ⟨f,h⟩ x c hc
    have aux {y : X} {d : ℝ} (p : Walk w x y d) : f y - f x ≤ d := by
      induction p with
      | nil => simp
      | @step y z c p ih => linarith [h y z]
    simpa using aux hc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} {U : Set E}
  {a : E → E →L[ℝ] Y q} {g : ℝ}

lemma backward (v : Convex ℝ U) (hg : 0 < g) (ha : holder U g a)
    {F : E → Y q} (d : ∀ x ∈ U, HasFDerivAt F (a x) x) : polygon U g a := by
  obtain ⟨C,hC,b⟩ := ha
  refine ⟨C,hC,fun i => paths.mpr ⟨fun x => F x i,fun x y => ?_⟩⟩
  let s := U ∩ Metric.closedBall x.val ‖y.val - x.val‖
  have hs : Convex ℝ s := v.inter (convex_closedBall _ _)
  have hx : x.val ∈ s := ⟨x.property,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hy : y.val ∈ s := ⟨y.property,by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have bound (z : E) (hz : z ∈ s) : ‖a z - a x‖ ≤ C * ‖y.val - x.val‖ ^ g := by
    refine (b x x.property z hz.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ?_ hg.le) hC)
    rw [←dist_eq_norm]
    exact hz.2
  have e := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (d z hz.1).hasFDerivWithinAt) bound hx hy
  have r := (norm_le_pi_norm _ i).trans e
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply] at r
  unfold weight
  linarith [le_trans (le_abs_self _) r]
end
end OMA.S_mo_325660

namespace OMA.S_mo_325660
noncomputable section
open Set Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} {U : Set E}
  {a : E → E →L[ℝ] Y q} {g : ℝ}

lemma forward (u : IsOpen U) (hg : 0 < g) (ha : holder U g a) (p : polygon U g a) :
    ∃ F : E → Y q, ∀ x ∈ U, HasFDerivAt F (a x) x := by
  classical
  obtain ⟨C,hC,b⟩ := ha
  obtain ⟨K,hK,test⟩ := p
  choose f hf using fun i => paths.mp (test i)
  let F (x : E) : Y q := fun i => if h : x ∈ U then f i ⟨x,h⟩ else 0
  have upper (i : Fin q × Bool) (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
      F y i - F x i ≤ a x (y - x) i + K * ‖y - x‖ ^ g * ‖y - x‖ := by
    simpa only [F,dif_pos hx,dif_pos hy,weight] using hf i ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨F,fun x hx => hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have ct : Continuous (fun y : E => (K+C) * ‖y - x‖ ^ g) :=
    continuous_const.mul ((Real.continuous_rpow_const hg.le).comp (continuous_id.sub continuous_const).norm)
  have sm : (K+C) * ‖x - x‖ ^ g < ε := by
    simpa [Real.zero_rpow hg.ne'] using he
  filter_upwards [u.mem_nhds hx,ct.continuousAt.eventually (gt_mem_nhds sm)] with y hy hs
  have R := Real.rpow_nonneg (norm_nonneg (y-x)) g
  have N := norm_nonneg (y-x)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg he.le N)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,abs_le]
  have err := (norm_le_pi_norm _ i).trans (((a y - a x).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right (b x hx y hy) N))
  rw [Real.norm_eq_abs,sub_apply,Pi.sub_apply] at err
  have lo := upper i y x hy hx
  rw [norm_sub_rev x y, ←neg_sub y x,map_neg,Pi.neg_apply] at lo
  have room := mul_le_mul_of_nonneg_right (le_of_lt hs : (K+C) * ‖y - x‖ ^ g ≤ ε) N
  constructor
  · linarith [(abs_le.mp err).1]
  · linarith [upper i x y hx hy,mul_nonneg (mul_nonneg hC R) N]

end
end OMA.S_mo_325660
open OMA.S_mo_325660
theorem OMA.solution : type_of% @OMA.S_mo_325660.main := by
  intro E _ _ U u v V q g hg R
  constructor
  · rintro ⟨a,r,h,b,p⟩
    obtain ⟨F,d⟩ := forward u hg b p
    refine ⟨a,r,h,b,F,d,fun smooth => ?_⟩
    apply (contDiffOn_infty_iff_fderiv_of_isOpen u).mpr
    exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,
      smooth.congr (fun x hx => (d x hx).fderiv)⟩
  · rintro ⟨a,r,h,b,F,d,_⟩
    exact ⟨a,r,h,b,backward v hg b d⟩
