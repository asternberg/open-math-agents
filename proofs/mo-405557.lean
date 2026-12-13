import OMAStatements.S_mo_405557

namespace OMA.S_mo_405557
noncomputable section
open Metric Set MvPolynomial
open scoped Classical

lemma valid {σ ι : Type} {g : ι → R σ} {p : R σ} (c : certified g p) {x : σ → ℝ}
    (h : ∀ i, 0 ≤ eval x (g i)) : 0 ≤ eval x p := by
  obtain ⟨n,b,s,w,nw,rfl⟩ := c
  simp only [map_sum,map_mul,map_prod,map_pow,eval_C]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (nw _) (sq_nonneg _))
    (Finset.prod_nonneg (fun j _ => h j)))

variable {d n m : ℕ} {p : Fin n → R (Fin d)}

lemma closedFeasible (p : Fin n → R (Fin d)) : IsClosed (feasible p) := by
  change IsClosed {x : V d | ∀ i, 0 ≤ eval x (p i)}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_eval _)

/-- A connected move reducing distance strictly at every non-anchor
point rules out any closed part of a separation missing the anchor.
The choice of move may be discontinuous and the set unbounded. -/
lemma glue {s : Set (V d)} (cl : IsClosed s) {a : V d} (ha : a ∈ s)
    (step : ∀ x ∈ s, ∃ y, segment ℝ x y ⊆ s ∧ dist y a ≤ dist x a/2) :
    IsConnected s := by
  refine ⟨⟨_,ha⟩,?_⟩
  apply isPreconnected_iff_subset_of_disjoint.mpr
  have reach (u v : Set (V d)) (hu : IsOpen u) (hv : IsOpen v) (cover : s ⊆ u ∪ v)
      (sep : s ∩ (u ∩ v) = ∅) (au : a ∈ u) : s ⊆ u := by
    intro z hz
    by_contra h
    obtain ⟨x,hx,eq⟩ := (cl.inter hu.isClosed_compl).exists_infDist_eq_dist
      ⟨z,hz,h⟩ a
    obtain ⟨y,path,dy⟩ := step x hx.1
    have hy := path (right_mem_segment _ _ _)
    have ox : x ∈ v := (cover hx.1).resolve_left hx.2
    have oy : y ∈ u := by
      by_contra b
      have le := infDist_le_dist_of_mem (x:=a) (show y ∈ s ∩ uᶜ from ⟨hy,b⟩)
      rw [eq,dist_comm a x,dist_comm a y] at le
      have ne : x ≠ a := fun e => hx.2 (e.symm ▸ au)
      linarith [dist_pos.mpr ne]
    obtain ⟨w,hw,huw,hvw⟩ := (convex_segment x y).isPreconnected u v hu hv
      (path.trans cover) ⟨y,right_mem_segment _ _ _,oy⟩ ⟨x,left_mem_segment _ _ _,ox⟩
    have into : w ∈ s ∩ (u ∩ v) := ⟨path hw,huw,hvw⟩
    rw [sep] at into
    exact into
  intro u v hu hv co sp
  rcases co ha with h|h
  · exact Or.inl (reach u v hu hv co sp h)
  · exact Or.inr (reach v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v]) h)

lemma contract (x y a : V d) (h : ∀ k,
    4*((d:ℝ)+1) * (y k - a k)^2 ≤ ∑ i, (x i-a i)^2) :
    dist y a ≤ dist x a / 2 := by
  have bound : ∑ i, (x i-a i)^2 ≤ d*(dist x a)^2 := by
    have l (i : Fin d) (hi : i ∈ Finset.univ) : (x i-a i)^2 ≤ (dist x a)^2 := by
      have e := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x a)).mp le_rfl i
      rw [Real.dist_eq] at e
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) e _
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ l
  apply (dist_pi_le_iff (by positivity)).mpr
  intro k
  have e := (h k).trans bound
  rw [Real.dist_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(d:ℝ)+1)
  nlinarith [sq_nonneg (dist x a)]

lemma negative (h : split p) : ¬IsPreconnected (feasible p) := by
  obtain ⟨x,hx,y,hy,f,q,l,r,c⟩ := h
  let U := {z : V d | eval z f < 0}
  let W := {z : V d | 0 < eval z f}
  have co : feasible p ⊆ U ∪ W := by
    intro z hz
    change eval z f < 0 ∨ 0 < eval z f
    apply lt_or_gt_of_ne
    intro e
    have v := valid c (x:=z) hz
    norm_num [e] at v
  intro conn
  obtain ⟨z,_,a,b⟩ := conn U W (isOpen_lt (continuous_eval _) continuous_const)
    (isOpen_lt continuous_const (continuous_eval _)) co ⟨x,hx,l⟩ ⟨y,hy,r⟩
  exact lt_asymm (show eval z f < 0 from a) b
end
end OMA.S_mo_405557

namespace OMA.S_mo_405557
noncomputable section
open MvPolynomial
variable {d n m : ℕ} {p : Fin n → R (Fin d)}

def liftPt (x : V d) (t : ℝ) : Option (Fin d) → ℝ
  | none => t
  | some i => x i

lemma subst (x : V d) (t : ℝ) (F : Fin d → R (Fin d)) (p : R (Fin d)) :
    eval (liftPt x t) (bind₁ (stepTo F) p) =
      eval (fun i => (1-t)*x i + t*eval x (F i)) p := by
  have e : (fun i => eval (liftPt x t) (stepTo F i)) =
      fun i => (1-t)*x i+t*eval x (F i) := by
    funext i
    rw [stepTo,map_add,map_mul,map_mul,eval_rename,map_sub,map_one,eval_X,eval_X]
    rfl
  rw [← e]
  exact eval₂Hom_bind₁ (RingHom.id ℝ) (liftPt x t) (stepTo F) p

lemma test (a : V d) (score : Fin m → R (Fin d)) (F : Fin m → Fin d → R (Fin d))
    (h : positive p a score F) : IsConnected (feasible p) := by
  obtain ⟨ha,hm,c⟩ := h
  apply glue (closedFeasible p) ha
  intro x hx
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun j => eval x (score j))
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  have reg (s) : 0 ≤ eval x (region p score j s) := by
    cases s with
    | inl i => exact hx i
    | inr k => rw [region,map_sub];exact sub_nonneg.mpr (best k (Finset.mem_univ _))
  let y : V d := fun i => eval x (F j i)
  refine ⟨y,?_,contract x y a ?_⟩
  · rintro _ ⟨s,t,hs,ht,e,rfl⟩ i
    have dom (v) : 0 ≤ eval (liftPt x t) (cylinder p score j v) := by
      cases v with
      | none =>
        rw [cylinder,map_mul,map_sub,map_one,eval_X]
        exact mul_nonneg ht (show 0 ≤ 1-t by linarith)
      | some k => rw [cylinder,eval_rename];exact reg k
    have l := valid ((c j).1 i) dom
    rw [subst,show 1-t=s by linarith] at l
    exact l
  · intro k
    have l := valid ((c j).2 k) reg
    simpa only [decrease,map_sub,map_sum,map_pow,map_mul,eval_X,eval_C,sub_nonneg] using l
end
end OMA.S_mo_405557

open OMA.S_mo_405557

theorem OMA.solution : type_of% @OMA.S_mo_405557.main := by
  constructor
  · intro σ ι _ _ g N b s
    let L : (Fin N → ℝ) →ₗ[ℝ] MvPolynomial σ ℝ :=
      ∑ j, (LinearMap.proj j).smulRight ((b j)^2 * ∏ i ∈ s j, g i)
    refine ⟨L,fun c => ?_⟩
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      MvPolynomial.smul_eq_C_mul,mul_assoc]
  intro d n p
  exact ⟨fun a _ s f h => test a s f h,negative⟩
