import OMAStatements.S_mo_444264

namespace OMA.S_mo_444264
noncomputable section
open Set Topology
open scoped ContDiff

lemma step (g h : ZMod 2) (p : Plane) : act (g+h) p = act g (act h p) := by
  have e : g+h=0 ↔ g=h := (by decide : ∀ a b : ZMod 2, a+b=0 ↔ a=b) g h
  rcases (show g=0 ∨ g=1 from (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) g) with rfl | rfl <;>
    rcases (show h=0 ∨ h=1 from (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) h) with rfl | rfl <;>
    simp only [act,e] <;> simp

lemma smooth (t : ℝ) : ContDiff ℝ ∞ (F t) := by
  unfold F
  fun_prop

lemma splitMap (t : ℝ) : ∃ L : Plane → ℝ, ContDiff ℝ ∞ L ∧ Function.LeftInverse L (F t) := by
  by_cases ht : t = 0
  · subst t
    exact ⟨Prod.fst,by fun_prop,fun x => by simp [F]⟩
  refine ⟨fun z => (t-z.2) * (2*t^2)⁻¹,by fun_prop,?_⟩
  intro x
  simp only [F]
  field_simp
  ring

lemma slice (t : ℝ) : IsClosedEmbedding (F t) := by
  obtain ⟨L,hL,e⟩ := splitMap t
  exact e.isClosedEmbedding hL.continuous (smooth t).continuous

lemma reflect (t x : ℝ) (ht : t ≠ 0) : F t (t⁻¹-x) = act 1 (F t x) := by
  simp only [act,one_ne_zero,ite_false,F]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

lemma stable (t : ℝ) (g : ZMod 2) : act g '' range (F t) = range (F t) := by
  have h (z) (hz : z ∈ range (F t)) : act g z ∈ range (F t) := by
    obtain ⟨x,rfl⟩ := hz
    by_cases ht : t = 0
    · exact ⟨x,by simp [act,ht,F]⟩
    rcases (show g=0 ∨ g=1 from (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) g) with rfl | rfl
    · exact ⟨x,by simp [act]⟩
    · exact ⟨_,reflect t x ht⟩
  refine Subset.antisymm (image_subset_iff.mpr fun {z} hz => h z hz) ?_
  intro z hz
  refine ⟨act g z,h z hz,?_⟩
  rw [←step,(by decide : ∀ a : ZMod 2, a+a=0) g]
  simp [act]

lemma escape : ¬ ∃ a : Time → ℝ, Continuous a ∧ ∀ t : Time, F t (a t) = act 1 (F t 0) := by
  rintro ⟨a,ha,ea⟩
  obtain ⟨B,hB⟩ := (isCompact_range ha).bddAbove
  let c := max B 1 + 1
  have cp : 1 < c := by unfold c; linarith [le_max_right B (1:ℝ)]
  have pc : 0 < c := zero_lt_one.trans cp
  let t : Time := ⟨c⁻¹,inv_pos.mpr pc |>.le,inv_le_one_of_one_le₀ cp.le⟩
  have nt : (t:ℝ) ≠ 0 := (inv_pos.mpr pc).ne'
  have e := (slice t).isEmbedding.injective ((ea t).trans (reflect t 0 nt).symm)
  have eq : a t = c := by simpa [t] using e
  have l : a t ≤ B := hB (mem_range_self _)
  rw [eq] at l
  unfold c at l
  linarith [le_max_left B (1:ℝ)]
end
end OMA.S_mo_444264

open OMA.S_mo_444264 Set Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_444264.main := by
  refine ⟨ZMod.card _,fun p => by simp [act],step,?_,?_,fun x => by simp [F],
    fun g x => by simp [act,F],fun t _ => ⟨smooth t,slice t,splitMap t,stable t⟩,?_,escape,?_⟩
  · intro g
    unfold act
    by_cases h : g = 0 <;> simp only [h,ite_false,ite_true] <;> fun_prop
  · unfold F
    fun_prop
  · rintro t ht ⟨e,he,hs⟩
    obtain ⟨x,hx⟩ := show F t 0 ∈ range e by rw [hs]; exact mem_range_self _
    have h := he 1 x
    rw [hx] at h
    have hc := congrArg Prod.snd h
    simp only [act,F,one_ne_zero,ite_false] at hc
    linarith [ht.1]
  · intro N M _ _ _ _ h r hc rc hj hm
    let T (p : N × Time) := (h p,p.2)
    have ti : Function.Injective T := by
      rintro ⟨x,t⟩ ⟨y,u⟩ e
      obtain rfl : t = u := congrArg Prod.snd e
      have eq : x = y := hj t (congrArg Prod.fst e)
      exact congrArg (fun z => (z,t)) eq
    have emb : IsEmbedding T := ((hc.prodMk continuous_snd).isClosedEmbedding ti).isEmbedding
    choose a ha using fun p : N × Time => hm p.2 p.1
    refine ⟨a,?_,ha⟩
    have cont : Continuous fun p : N × Time => (a p,p.2) := by
      apply emb.continuous_iff.mpr
      simpa only [Function.comp_def,T,ha] using (rc.comp hc).prodMk continuous_snd
    exact cont.fst
