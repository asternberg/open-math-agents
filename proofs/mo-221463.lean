import OMAStatements.S_mo_221463

namespace OMA.S_mo_221463
noncomputable section
open Set Topology Filter
open scoped ContDiff Classical
variable {X I E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ}

lemma every {A L : Type} [TopologicalSpace A] {f : A → L → Prop}
    (h : ∀ i, IsClosed {a | f a i}) : IsClosed {a | ∀ i, f a i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma both {A : Type} [TopologicalSpace A] {P Q : A → Prop}
    (p : IsClosed {a | P a}) (q : IsClosed {a | Q a}) : IsClosed {a | P a ∧ Q a} :=
  p.inter q

lemma cond {A : Type} [TopologicalSpace A] {P : Prop} {Q : A → Prop}
    (h : IsClosed {a | Q a}) : IsClosed {a | P → Q a} := by
  by_cases hp : P <;> simp [hp,h]

lemma closedPlane (k n : ℕ) (aff : Bool) : IsClosed {y : Y n | plane k aff y} := by
  unfold plane
  refine both (every fun i => every fun j => ?_) (both (every fun i => every fun j => ?_)
    (both ?_ (both (every fun i => ?_) (cond ?_))))
  all_goals apply isClosed_eq <;> fun_prop

lemma closedTest (c : I → E → X) (b : Bounds X I E) (n k : ℕ) (aff : Bool)
    (r : Request X I E) : IsClosed {a : Table X I E n | check c b k aff a r} := by
  cases r with
  | target x =>
    exact (closedPlane k n aff).preimage (show Continuous (fun a : Table X I E n => a.1 x) by fun_prop)
  | near x y t =>
    simp only [check]
    apply cond;apply cond;apply isClosed_le <;> fun_prop
  | far x y t =>
    simp only [check]
    apply cond;apply cond;apply isClosed_le <;> fun_prop
  | base i x =>
    simp only [check]
    apply isClosed_eq <;> fun_prop
  | slope i x v =>
    simp only [check,applyJ]
    apply cond;apply isClosed_le <;> fun_prop
  | remainder i j x y t =>
    simp only [check,applyJ]
    apply cond;apply cond;apply isClosed_le <;> fun_prop

lemma together {c : I → E → X} {aff : Bool} (h : feasible c n k aff) :
    ∃ (b : Bounds X I E) (a : Table X I E n), positive b ∧ ∀ r, check c b k aff a r := by
  obtain ⟨b,bp,h⟩ := h
  have hc : IsCompact (box b n) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_closedBall _ _)
  have he := hc.inter_iInter_nonempty
    (fun r => {a : Table X I E n | check c b k aff a r}) (closedTest c b n k aff)
  have l (s : Finset (Request X I E)) : (box b n ∩ ⋂ r ∈ s,
      {a : Table X I E n | check c b k aff a r}).Nonempty := by
    obtain ⟨a,ha,v⟩ := h s
    exact ⟨a,ha,mem_iInter₂.mpr v⟩
  obtain ⟨a,_,v⟩ := he l
  exact ⟨b,a,bp,fun r => mem_iInter.mp v r⟩
end
end OMA.S_mo_221463

namespace OMA.S_mo_221463
noncomputable section
open Set Topology Filter
open scoped ContDiff Classical
variable {X I E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ}
variable {Y' : Type} [MetricSpace Y']

lemma chooseRadii {f : X → Y'} (h : IsEmbedding f) (x : X) (ε : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y,
    (0 < ε → dist y x < δ → dist (f y) (f x) ≤ ε) ∧
    (0 < ε → ε ≤ dist y x → δ ≤ dist (f y) (f x)) := by
  by_cases he : 0 < ε
  · obtain ⟨d,hd,ud⟩ := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x:=x)) ε he
    have z : Metric.ball x ε ∈ comap f (𝓝 (f x)) := by
      rw [← isInducing_iff_nhds.mp h.isInducing]
      exact Metric.ball_mem_nhds _ he
    obtain ⟨U,u,w⟩ := Filter.mem_comap.mp z
    obtain ⟨a,ha,ua⟩ := Metric.mem_nhds_iff.mp u
    refine ⟨min d a,lt_min hd ha,fun y => ⟨fun _ h' => (ud (lt_of_lt_of_le h' (min_le_left _ _))).le,?_⟩⟩
    intro _ l
    refine (min_le_right _ _).trans (le_of_not_gt ?_)
    exact fun e => (not_lt_of_ge l) (w (show y ∈ f ⁻¹' U from ua e))
  · exact ⟨1,one_pos,fun _ => ⟨fun p => False.elim (he p),fun p => False.elim (he p)⟩⟩

lemma recoverTopology {f : X → Y'} (r : X → ℝ → ℝ)
    (rp : ∀ x ε, 0 < ε → 0 < r x ε)
    (a : ∀ x y ε, 0 < ε → dist y x < r x ε → dist (f y) (f x) ≤ ε)
    (b : ∀ x y ε, 0 < ε → ε ≤ dist y x → r x ε ≤ dist (f y) (f x)) :
    IsEmbedding f := by
  rw [isEmbedding_iff,isInducing_iff_nhds]
  constructor
  · intro x
    apply le_antisymm
    · rw [←Filter.tendsto_iff_comap]
      apply Metric.tendsto_nhds.mpr
      intro ε h
      filter_upwards [Metric.ball_mem_nhds x (rp x _ (half_pos h))] with y hy
      exact lt_of_le_of_lt (a x y _ (half_pos h) hy) (half_lt_self h)
    · intro U hU
      obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hU
      refine Filter.mem_comap.mpr ⟨_,Metric.ball_mem_nhds (f x) (rp x ε he),?_⟩
      intro y hy
      exact sub (lt_of_not_ge (fun d => (not_lt_of_ge (b x y ε he d)) hy))
  · intro x y e
    by_contra ne
    have l := dist_pos.mpr ne
    have w := b y x _ l le_rfl
    rw [e,dist_self] at w
    exact (not_lt_of_ge w) (rp y _ l)
end
end OMA.S_mo_221463

namespace OMA.S_mo_221463
noncomputable section
open Set Topology Filter
open scoped ContDiff Classical
variable {X I E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ}
def jets (f : E → Y n) : (j : ℕ) → E → J E n j
  | 0 => f
  | j+1 => fderiv ℝ (jets f j)

lemma smoothJets {f : E → Y n} (hf : ContDiff ℝ ∞ f) :
    ∀ j, ContDiff ℝ ∞ (jets f j) := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih => exact (contDiff_infty_iff_fderiv.mp ih).2

lemma smallError {f : E → Y n} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E) (ε : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y, 0 < ε → dist y x < d →
      ‖jets f j y - jets f j x - applyJ (jets f (j+1) x) (y-x)‖ ≤ ε * ‖y-x‖ := by
  by_cases he : 0 < ε
  · have h := ((contDiff_infty_iff_fderiv.mp (smoothJets hf j)).1 x).hasFDerivAt
    obtain ⟨d,hd,l⟩ := Metric.mem_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp h) he)
    exact ⟨d,hd,fun y _ hy => l (show y ∈ Metric.ball x d from hy)⟩
  · exact ⟨1,one_pos,fun _ h => False.elim (he h)⟩

lemma forward {c : I → E → X} {aff : Bool} (H : embeds c n k aff) : feasible c n k aff := by
  obtain ⟨f,hf,hp,hj⟩ := H
  choose r hr using fun x ε => chooseRadii hf x ε
  choose t ht using fun i j x ε => smallError (hj i).1 j x ε
  let F (j : ℕ) (i : I) := jets (f ∘ c i) j
  let b : Bounds X I E := ⟨r,t,fun i x v => ‖fderiv ℝ (f ∘ c i) x v‖,fun x => ‖f x‖,fun j i x => ‖F j i x‖⟩
  refine ⟨b,⟨fun x ε _ => (hr x ε).1,fun i j x ε _ => (ht i j x ε).1,?_⟩,?_⟩
  · intro i x v hv
    apply norm_pos_iff.mpr
    simpa only [map_zero] using ((hj i).2 x).ne hv
  · intro S
    refine ⟨(f,F),⟨fun x _ => ?_,fun j _ i _ x _ => ?_⟩,?_⟩
    · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right])
    · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right])
    intro q _
    cases q with
    | target x => exact hp x
    | near x y ε => exact ((hr x ε).2 y).1
    | far x y ε => exact ((hr x ε).2 y).2
    | base i x => exact rfl
    | slope i x v => exact fun _ => le_rfl
    | remainder i j x y ε => exact (ht i j x ε).2 y
end
end OMA.S_mo_221463

namespace OMA.S_mo_221463
noncomputable section
open Set Topology Filter
open scoped ContDiff Classical
variable {X I E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ}
lemma reverseTest {c : I → E → X} {aff : Bool} (H : feasible c n k aff) : embeds c n k aff := by
  obtain ⟨b,a,bp,all⟩ := together H
  refine ⟨a.1,recoverTopology b.radius bp.1 (fun x y ε => all (.near x y ε))
    (fun x y ε => all (.far x y ε)),fun x => all (.target x),?_⟩
  intro i
  let F (j : ℕ) : E → J E n j := a.2 j i
  have d (j : ℕ) (x : E) : HasFDerivAt (F j) (show E →L[ℝ] J E n j from F (j+1) x) x := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε he
    filter_upwards [Metric.ball_mem_nhds x (bp.2.1 i j x ε he)] with y hy
    exact all (.remainder i j x y ε) he hy
  have eq (j : ℕ) : fderiv ℝ (F j) = (show E → E →L[ℝ] J E n j from F (j+1)) :=
    funext fun x => (d j x).fderiv
  have smooth (m : ℕ) : ∀ j, ContDiff ℝ (m : ℕ∞ω) (F j) := by
    induction m with
    | zero =>
      intro j
      rw [Nat.cast_zero,contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (d j x).continuousAt
    | succ m ih =>
      intro j
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv,eq]
      exact ⟨fun x => (d j x).differentiableAt,by simp,ih (j+1)⟩
  have base : (show E → Y n from F 0) = a.1 ∘ c i :=
    funext fun x => all (.base i x)
  rw [←base]
  refine ⟨contDiff_infty.mpr fun m => smooth m 0,?_⟩
  intro x
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have h : b.lower i x v ≤ ‖fderiv ℝ (F 0) x v‖ := by
    rw [eq]
    exact all (.slope i x v) hn
  change fderiv ℝ (F 0) x v = 0 at hv
  rw [hv,norm_zero] at h
  exact (not_lt_of_ge h) (bp.2.2 i x v hn)
end
end OMA.S_mo_221463

open OMA.S_mo_221463
theorem OMA.solution : type_of% @OMA.S_mo_221463.main := by
  intro X I E _ _ _ _ c n k aff
  exact ⟨forward,reverseTest⟩
