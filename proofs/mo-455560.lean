import OMAStatements.S_mo_455560
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub

/-!
The proof uses two forms of the Besicovitch covering theorem. Disjoint
almost-everywhere covers recover the distortion profile. Fine covers with
controlled total measure convert the tails of the excess measures into
a critical Hausdorff null estimate. Both are available in Mathlib.
-/

namespace Welding

open OMA.S_mo_455560 MeasureTheory Set Metric
open scoped ENNReal Topology

variable {Γ : Set ℂ} {f g : Chart Γ} {h : Angle ≃ₜ Angle}

noncomputable def traceMap (f : Chart Γ) (x : Angle) : ℂ := (f x).val

lemma traceEmbedding (f : Chart Γ) : MeasurableEmbedding (traceMap f) := by
  have hc : Continuous (traceMap f) := continuous_subtype_val.comp f.continuous
  exact (hc.isClosedEmbedding (Subtype.val_injective.comp f.injective)).measurableEmbedding

instance sideFinite (f : Chart Γ) : IsFiniteMeasure (side f) := by
  unfold side
  infer_instance

lemma side_apply (f : Chart Γ) (E : Set ℂ) :
    (side f) E = volume ((traceMap f) ⁻¹' E) := (traceEmbedding f).map_apply _ E

lemma side_real (f : Chart Γ) (E : Set ℂ) :
    (side f).real E = volume.real ((traceMap f) ⁻¹' E) := by
  rw [measureReal_def, side_apply, measureReal_def]

lemma preimage_link (hw : ∀ x, g x = f (h x)) (E : Set ℂ) :
    h '' ((traceMap g) ⁻¹' E) = (traceMap f) ⁻¹' E := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (g y).val ∈ E at hy
    rw [hw] at hy
    exact hy
  · intro hx
    refine ⟨h.symm x,?_,h.apply_symm_apply _⟩
    change (g (h.symm x)).val ∈ E
    rw [hw, h.apply_symm_apply]
    exact hx

lemma transport (hw : ∀ x, g x = f (h x)) {t K : ℝ} (ha : Angular h t K)
    (E : Set ℂ) (hE : MeasurableSet E) :
    (side f).real E ≤ t * (side g).real E + K := by
  rw [side_real, side_real, ← preimage_link hw]
  exact ha _ ((traceEmbedding g).measurable hE)

lemma to_disk (hw : ∀ x, g x = f (h x)) {t K δ : ℝ} (ha : Angular h t K) :
    DiskTest Γ (side f) (side g) t K δ := by
  intro P r _ hd
  rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall),
      ← measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)]
  exact transport hw ha _ (P.measurableSet_biUnion fun _ _ => measurableSet_closedBall)

lemma trace_image (hw : ∀ x, g x = f (h x)) (A : Set Angle) :
    (side f) (traceMap g '' A) = volume (h '' A) ∧
    (side g) (traceMap g '' A) = volume A := by
  rw [side_apply, side_apply, ← preimage_link hw, preimage_image_eq _ (traceEmbedding g).injective]
  exact ⟨rfl,rfl⟩

end Welding

namespace Welding

open OMA.S_mo_455560 MeasureTheory Set Metric
open scoped ENNReal Topology

variable {Γ : Set ℂ} {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {t K δ : ℝ}

/-- A bound on finite disk packs controls an arbitrary subset of the loop
from inside any open neighbourhood. Only the first measure needs a
disjoint almost-everywhere cover. -/
lemma pack_in_open (ht : 0 ≤ t) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hd : DiskTest Γ μ ν t K δ) {E V : Set ℂ} (hE : E ⊆ Γ)
    (hV : IsOpen V) (hEV : E ⊆ V) :
    μ.real E ≤ t * ν.real V + K := by
  classical
  let radii := fun z : ℂ => {r : ℝ | closedBall z r ⊆ V}
  have hf : ∀ z ∈ E, ∀ ε > (0:ℝ), (radii z ∩ Ioo 0 ε).Nonempty := by
    intro z hz ε hε
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hEV hz))
    exact ⟨min r (ε/2), closedBall_subset_closedBall (min_le_left _ _) |>.trans hsub,
      lt_min hr (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨S,r,hS,hSE,hr,hae,hdis⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ radii E hf (fun _ => δ)
      (fun _ _ => hδ)
  let B := fun z : ℂ => closedBall z (r z)
  have hmeas : ∀ z, MeasurableSet (B z) := fun _ => measurableSet_closedBall
  have bound : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ S →
      ∑ z ∈ F, μ (B z) ≤ ENNReal.ofReal (t * ν.real V + K) := by
    intro F hF
    have hdis' : (F : Set ℂ).PairwiseDisjoint B := hdis.subset hF
    have hsub : (⋃ z ∈ F, B z) ⊆ V := by
      exact iUnion₂_subset fun z hz => (hr z (hF hz)).1
    have hsum := hd F r (fun z hz => ⟨hE (hSE (hF hz)), (hr z (hF hz)).2⟩) hdis'
    have hν := measureReal_mono (μ := ν) hsub
    rw [measureReal_biUnion_finset hdis' (fun z _ => hmeas z)] at hν
    rw [← measure_biUnion_finset hdis' (fun z _ => hmeas z)]
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
      (add_nonneg (mul_nonneg ht measureReal_nonneg) hK)]
    rw [← measureReal_def, measureReal_biUnion_finset hdis' (fun z _ => hmeas z)]
    exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left hν ht) _)
  have hle := measure_mono_ae (ae_le_set.mpr hae)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg ht measureReal_nonneg) hK)
  apply hle.trans
  rw [measure_biUnion hS hdis (fun z _ => hmeas z), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hb := bound (F.image Subtype.val) (by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact x.property)
  rw [Finset.sum_image (Subtype.val_injective.injOn)] at hb
  exact hb

lemma recover (ht : 0 ≤ t) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hd : DiskTest Γ μ ν t K δ) {E : Set ℂ} (hE : E ⊆ Γ) :
    μ.real E ≤ t * ν.real E + K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let e := ε/(t+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨V,hEV,hV,hν⟩ := E.exists_isOpen_le_add ν (ENNReal.ofReal_pos.mpr he).ne'
  have hne : ν E + ENNReal.ofReal e ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hne hν
  rw [ENNReal.toReal_add (measure_ne_top ν _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at hreal
  have heq : e * (t+1) = ε := div_mul_cancel₀ _ (by positivity)
  change ν.real V ≤ ν.real E + e at hreal
  have bound := pack_in_open ht hK hδ hd hE hV hEV
  linarith only [bound, he, heq, mul_le_mul_of_nonneg_left hreal ht]

lemma disk_iff {f g : Chart Γ} {h : Angle ≃ₜ Angle}
    (hw : ∀ x, g x = f (h x)) (ht : 0 ≤ t) (hK : 0 ≤ K) (hδ : 0 < δ) :
    Angular h t K ↔ DiskTest Γ (side f) (side g) t K δ := by
  refine ⟨to_disk hw, fun hd A _ => ?_⟩
  have hsub : traceMap g '' A ⊆ Γ := by
    rintro _ ⟨x,_,rfl⟩
    exact (g x).property
  have hb := recover ht hK hδ hd hsub
  obtain ⟨h1,h2⟩ := trace_image hw A
  rwa [measureReal_def,measureReal_def,h1,h2] at hb

end Welding

namespace Welding

open OMA.S_mo_455560 MeasureTheory Set Metric
open scoped ENNReal Topology

/-- The optimal additive slack is the mass of the positive part.
We need just the upper bound and the resulting domination. -/
lemma defect {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (bound : ∀ E : Set ℂ, MeasurableSet E → μ.real E ≤ t * ν.real E + K) :
    ∃ ξ : Measure ℂ, ξ univ ≤ ENNReal.ofReal K ∧
      ∀ E : Set ℂ, μ.real E ≤ t * ν.real E + ξ.real E := by
  let τ := ENNReal.ofReal t • ν
  have : IsFiniteMeasure τ := by
    constructor
    rw [show τ = ENNReal.ofReal t • ν from rfl, Measure.smul_apply, smul_eq_mul]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _))
  obtain ⟨A,hA⟩ := exists_isHahnDecomposition τ μ
  let ξ := μ.restrict A - τ.restrict A
  have hξ : ξ + τ.restrict A = μ.restrict A :=
    Measure.sub_add_cancel_of_le hA.le_on
  have hfinite : IsFiniteMeasure ξ := by
    constructor
    apply lt_of_le_of_lt (Measure.sub_le (μ := μ.restrict A) (ν := τ.restrict A) univ)
    exact measure_lt_top _ _
  have htau (E : Set ℂ) : τ.real E = t * ν.real E := by
    simp only [measureReal_def, τ, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
  refine ⟨ξ, ?_, ?_⟩
  · have eq := congrArg (fun ρ : Measure ℂ => ρ univ) hξ
    change (ξ + τ.restrict A) univ = (μ.restrict A) univ at eq
    rw [Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at eq
    have hr := congrArg ENNReal.toReal eq
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
    change ξ.real univ + τ.real A = μ.real A at hr
    rw [htau] at hr
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hK]
    change ξ.real univ ≤ K
    linarith only [bound A hA.measurableSet,hr]
  · have hle : μ ≤ ξ + τ := by
      calc
        μ = μ.restrict A + μ.restrict Aᶜ := (Measure.restrict_add_restrict_compl hA.measurableSet).symm
        _ ≤ μ.restrict A + τ.restrict Aᶜ := add_le_add_right hA.ge_on_compl _
        _ = ξ + τ := by rw [← hξ,add_assoc,Measure.restrict_add_restrict_compl hA.measurableSet]
    intro E
    have hh := ENNReal.toReal_mono (measure_ne_top (ξ + τ) E) (hle E)
    rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hh
    change μ.real E ≤ ξ.real E + τ.real E at hh
    rwa [htau,add_comm] at hh

end Welding

namespace Welding

open OMA.S_mo_455560 MeasureTheory Metric Set Filter
open scoped ENNReal Topology

lemma diam_disk (z : ℂ) {r : ℝ} :
    ediam (closedBall z r) ≤ ENNReal.ofReal (2*r) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [two_mul]
  exact (dist_triangle_right x y z).trans
    (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))

/-- A fine family suffices. No doubling assumption on either side of
the welding or on the auxiliary measure is needed. -/
lemma density_bound (μ : Measure ℂ) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    {E : Set ℂ} (hE : E ⊆ Thick μ s) :
    μH[s] E ≤ (2:ℝ≥0∞) ^ s * μ E := by
  classical
  let u := fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)
  have up (n : ℕ) : 0 < u n := by unfold u; positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at hz
  have hmul := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)^s)
    (tendsto_const_nhds (x := μ E) |>.add hz)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hs (by simp)))
  rw [add_zero] at hmul
  refine ge_of_tendsto' hmul fun j => ?_
  let good (n : ℕ) (z : ℂ) := {r : ℝ | 0 < r ∧ r < u n ∧ r ^ s ≤ μ.real (closedBall z r)}
  have fine (n : ℕ) : ∀ z ∈ E, ∀ δ > (0:ℝ), (good n z ∩ Ioo 0 δ).Nonempty := by
    intro z h δ hδ
    obtain ⟨r,hr,hru,hb⟩ := hE h (min (u n) δ) (lt_min (up n) hδ)
    exact ⟨r, ⟨hr,(lt_min_iff.mp hru).1,hb⟩, hr, (lt_min_iff.mp hru).2⟩
  choose t r hct ht hr hc hb using fun n : ℕ =>
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ
      (ENNReal.ofReal_pos.mpr (up j)).ne' (good n) E (fine n)
  let (n : ℕ) : Countable (t n) := (hct n).to_subtype
  let F := fun (n : ℕ) (z : t n) => closedBall z.val (r n z.val)
  have hr0 : Tendsto (fun n => ENNReal.ofReal (2 * u n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hu.const_mul 2)
  have ht' (n : ℕ) (z : t n) : ediam (F n z) ≤ ENNReal.ofReal (2*u n) :=
    (diam_disk _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hr n z.val z.property).2.1.le (by norm_num)))
  have hc' (n : ℕ) : E ⊆ ⋃ z : t n, F n z := by
    intro x hx
    obtain ⟨z,hz'⟩ := mem_iUnion.mp (hc n hx)
    obtain ⟨hzt,hx'⟩ := mem_iUnion.mp hz'
    exact mem_iUnion.mpr ⟨⟨z,hzt⟩,hx'⟩
  apply (Measure.hausdorffMeasure_le_liminf_tsum s E _ hr0 F
    (Eventually.of_forall ht') (Eventually.of_forall hc')).trans
  refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
  calc
    _ ≤ ∑' z : t n, (2:ℝ≥0∞)^s * μ (F n z) := by
      refine ENNReal.tsum_le_tsum fun z => ?_
      have ⟨hrp,_,hh⟩ := hr n z.val z.property
      apply (ENNReal.rpow_le_rpow (diam_disk z.val (r := r n z.val)) hs).trans
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ hs,
        ENNReal.ofReal_rpow_of_nonneg hrp.le hs]
      norm_num only [ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal hh) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (hb n) _

end Welding

namespace Welding

open Filter
open scoped Topology

/-- Select a dyadic test so that t r^(b-a) lies strictly above 1/4
and at or below 1/2. Its index can be forced beyond any cutoff. -/
lemma choose_scale {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ n : ℕ, N ≤ n ∧ ((2:ℝ)^n)*r^(b-a) ≤ 1/2 ∧ 1 < 4*((2:ℝ)^n)*r^(b-a) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have ht : Tendsto (fun x : ℝ => x^(b-a)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (b-a) (Or.inr hd.le)).tendsto
    rwa [Real.zero_rpow hd.ne'] at h
  have he := ht.eventually_lt_const (show 0 < 1/(2*(2:ℝ)^N) by positivity)
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ
  have h1 : r^(b-a) < 1/(2*(2:ℝ)^N) := hf (y := r)
    (by rwa [Real.dist_eq,sub_zero,abs_of_pos hr])
  have hpow : 0 < r^(b-a) := by positivity
  have h2 : (2:ℝ)^N < 1/(2*r^(b-a)) := by
    rw [lt_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  obtain ⟨n,hn,hnext⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N)).trans h2.le) (by norm_num : (1:ℝ)<2)
  have hN : N ≤ n := by
    by_contra! hh
    exact (not_le_of_gt (h2.trans hnext)) (pow_le_pow_right₀ (by norm_num) hh)
  rw [le_div_iff₀ (by positivity)] at hn
  rw [div_lt_iff₀ (by positivity), pow_succ] at hnext
  exact ⟨n,hN,by linarith,by linarith⟩

/-- One large disk gives a lower bound on its weighted defect. -/
lemma cost {a b s p r t u v w : ℝ} (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : a-p*(b-a) ≤ s)
    (ht : 0 < t) (lo : 1 < 4*t*r^(b-a)) (hi : t*r^(b-a) ≤ 1/2)
    (he : u ≤ t*v+w) (hu : r^a ≤ u) (hv : v ≤ r^b) :
    r^s ≤ 2 * 4^p * t^p * w := by
  have ha : 0 < r^a := by positivity
  have hw : r^a ≤ 2*w := by
    have hmul := mul_le_mul_of_nonneg_right hi ha.le
    rw [mul_assoc, ← Real.rpow_add hr, sub_add_cancel] at hmul
    linarith only [he,hu,hmul,mul_le_mul_of_nonneg_left hv ht.le]
  have hk : (r^(b-a))⁻¹ ≤ 4*t := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    exact lo.le
  calc
    _ ≤ r^(a-p*(b-a)) := Real.rpow_le_rpow_of_exponent_ge hr hr1 hs
    _ = r^a * ((r^(b-a))⁻¹)^p := by
      rw [Real.rpow_sub hr, mul_comm p, Real.rpow_mul hr.le, Real.inv_rpow (by positivity),
        div_eq_mul_inv]
    _ ≤ (2*w) * (4*t)^p := mul_le_mul hw (Real.rpow_le_rpow (by positivity) hk hp)
      (by positivity) (ha.le.trans hw)
    _ = _ := by rw [Real.mul_rpow (by norm_num) ht.le]; ring

end Welding

namespace Welding

open OMA.S_mo_455560 MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- Sum the weighted excess measures beyond an arbitrary dyadic cutoff.
Every contrast point has upper s-density at least one for every such
tail. The total masses of the tails tend to zero. -/
lemma endpoint {Γ : Set ℂ} {f g : Chart Γ} {h : Angle ≃ₜ Angle}
    (hw : ∀ x, g x = f (h x)) {p : ℝ} {D : ℕ → ℝ} (hp : 0 ≤ p)
    (hD : ∀ n, 0 ≤ D n) (ht : ∀ n : ℕ, Angular h (2^n) (D n))
    (hsum : Summable (fun n : ℕ => ((2:ℝ)^n)^p * D n))
    {a b s : ℝ} (hab : a < b) (hs : 0 ≤ s) (he : a-p*(b-a) ≤ s) :
    μH[s] (Contrast Γ (side f) (side g) a b) = 0 := by
  classical
  choose ξ hξ hmajor using fun n : ℕ =>
    defect (μ := side f) (ν := side g) (t := 2^n) (by positivity)
      (hD n) (transport hw (ht n))
  let w := fun n : ℕ => 2 * (4:ℝ)^p * ((2:ℝ)^n)^p
  have hwpos (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have hseries : Summable (fun n : ℕ => w n * D n) := by
    simpa only [w, mul_assoc] using hsum.mul_left (2 * (4:ℝ)^p)
  let T := fun N : ℕ => ∑' k : ℕ, w (k+N) * D (k+N)
  have hT : Tendsto T atTop (𝓝 0) := tendsto_sum_nat_add (fun n => w n * D n)
  have htend := ENNReal.tendsto_ofReal hT
  rw [ENNReal.ofReal_zero] at htend
  have hm := ENNReal.Tendsto.const_mul (a := (2:ℝ≥0∞)^s) htend
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hs (by simp)))
  rw [mul_zero] at hm
  refine le_antisymm (ge_of_tendsto' hm fun N => ?_) bot_le
  let pieces := fun k : ℕ => ENNReal.ofReal (w (k+N)) • ξ (k+N)
  let η := Measure.sum pieces
  have hη : η univ ≤ ENNReal.ofReal (T N) := by
    have ha : Summable (fun k => w (k+N) * D (k+N)) :=
      (summable_nat_add_iff N).mpr hseries
    unfold η T
    rw [Measure.sum_apply_of_countable, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hwpos _) (hD _)) ha]
    apply ENNReal.tsum_le_tsum
    intro k
    unfold pieces
    rw [Measure.smul_apply,smul_eq_mul, ENNReal.ofReal_mul (hwpos _)]
    exact mul_le_mul_right (hξ _) _
  have hfin : IsFiniteMeasure η := ⟨lt_of_le_of_lt hη ENNReal.ofReal_lt_top⟩
  have hterm (n : ℕ) (hn : N ≤ n) (E : Set ℂ) :
      w n * (ξ n).real E ≤ η.real E := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k + N := ⟨n-N, by omega⟩
    have hle : pieces k E ≤ η E := by
      unfold η
      rw [Measure.sum_apply_of_countable]
      exact ENNReal.le_tsum _ 
    have hlt := ENNReal.toReal_mono (measure_ne_top η E) hle
    unfold pieces at hlt
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hwpos _)] at hlt
    exact hlt
  apply le_trans (density_bound η hs ?_)
  · exact mul_le_mul_right ((measure_mono (subset_univ _)).trans hη) _
  intro z hz δ hδ
  obtain ⟨ρ,hρ,choose_n⟩ := choose_scale hab N
  obtain ⟨r,hr,hsmall,hl,hu⟩ := hz.2 (min 1 (min δ ρ))
    (lt_min zero_lt_one (lt_min hδ hρ))
  obtain ⟨hr1,hrr⟩ := lt_min_iff.mp hsmall
  obtain ⟨hrδ,hrρ⟩ := lt_min_iff.mp hrr
  obtain ⟨n,hn,hi,lo⟩ := choose_n r hr hrρ
  refine ⟨r,hr,hrδ,?_⟩
  exact (cost hp hr hr1.le he (by positivity) lo hi (hmajor n _) hl hu).trans
    (hterm n hn _)

end Welding

namespace Welding

open OMA.S_mo_455560 MeasureTheory Set Metric
open scoped ENNReal NNReal

lemma slack {a b p s : ℝ} (hab : a < b) (hp : 0 < p)
    (hs : a - p * (b-a) < s) :
    ∃ ε : ℝ, 0 < ε ∧ ε < p ∧ a+ε < b-ε ∧
      a+ε - (p-ε)*((b-ε)-(a+ε)) ≤ s := by
  have hden : 0 < 1+2*p+(b-a) := by linarith
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hp (lt_min
    (show 0 < (b-a)/2 by linarith)
    (div_pos (sub_pos.mpr hs) hden)))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨hd,hb⟩ := lt_min_iff.mp he₂
  rw [lt_div_iff₀ hden] at hb
  exact ⟨ε,hε,he₁,by linarith,by nlinarith only [hb,sq_nonneg ε]⟩

lemma summable_slack {p ε : ℝ} (he : 0 < ε) (C : ℝ) :
    Summable (fun n : ℕ => ((2:ℝ)^n)^(p-ε) * (C * ((2:ℝ)^n)^(-p))) := by
  have h := (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_neg_of_pos he))).mul_left C
  refine h.congr fun n => ?_
  rw [Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2), mul_left_comm _ C,
    ← Real.rpow_add (by positivity), show p-ε + -p = -ε by ring]

lemma joint_le_contrast {Γ : Set ℂ} {μ ν : Measure ℂ} {a b ε : ℝ} (he : 0 < ε) :
    Joint Γ μ ν a b ⊆ Contrast Γ μ ν (a+ε) (b-ε) := by
  rintro z ⟨hz, ha, hb⟩
  refine ⟨hz, fun δ hδ => ?_⟩
  obtain ⟨u,hu,h₁⟩ := ha ε he
  obtain ⟨v,hv,h₂⟩ := hb ε he
  obtain ⟨r,hr,hsmall⟩ := exists_between (lt_min hδ (lt_min hu hv))
  obtain ⟨hδr,huv⟩ := lt_min_iff.mp hsmall
  exact ⟨r,hr,hδr,(h₁ r hr (lt_min_iff.mp huv).1).1,(h₂ r hr (lt_min_iff.mp huv).2).2⟩

/-- Pass from summable angular costs to a weak power bound by shrinking
the moment exponent while allowing small slack in both local dimensions. -/
lemma joint_estimate {Γ : Set ℂ} {f g : Chart Γ} {h : Angle ≃ₜ Angle}
    (hw : ∀ x, g x = f (h x)) {p C : ℝ} (hp : 0 < p) (hc : 0 ≤ C)
    (ht : ∀ n : ℕ, Angular h (2^n) (C*((2:ℝ)^n)^(-p)))
    {a b : ℝ} (hab : a < b) :
    dimH (Joint Γ (side f) (side g) a b) ≤ ENNReal.ofReal (a-p*(b-a)) ∧
    (a-p*(b-a) < 0 → Joint Γ (side f) (side g) a b = ∅) := by
  have null (s : ℝ) (hs : 0 ≤ s) (hlt : a-p*(b-a) < s) :
      μH[s] (Joint Γ (side f) (side g) a b) = 0 := by
    obtain ⟨ε,he,hep,hab',hb⟩ := slack hab hp hlt
    exact measure_mono_null (joint_le_contrast he)
      (endpoint hw (sub_nonneg.mpr hep.le) (fun _ => by positivity)
        ht (summable_slack he C) hab' hs hb)
  constructor
  · refine dimH_le fun d hd => ?_
    have hle : (d:ℝ) ≤ a-p*(b-a) := by
      by_contra! h
      have hzero := null d d.property h
      exact (ne_of_eq_of_ne hzero ENNReal.zero_ne_top) hd
    simpa using ENNReal.ofReal_le_ofReal hle
  · intro h
    by_contra hn
    have hc' := Measure.one_le_hausdorffMeasure_zero_of_nonempty (nonempty_iff_ne_empty.mpr hn)
    rw [null 0 le_rfl h] at hc'
    exact not_le_of_gt zero_lt_one hc'

end Welding

namespace Welding
open OMA.S_mo_455560 MeasureTheory Set
open scoped ENNReal

lemma null_thick {μ : Measure ℂ} [IsFiniteMeasure μ] {A : Set ℂ}
    {s : ℝ} (hs : 0 ≤ s) (ha : μ A = 0) :
    μH[s] (A ∩ Thick μ s) = 0 := by
  have h := density_bound μ hs (inter_subset_right (s := A))
  rw [measure_mono_null inter_subset_left ha, mul_zero] at h
  exact le_antisymm h bot_le

/-- For a singular welding, each point is on a null set for one
of the two measures. The high-density sequences may be different. -/
lemma singular {Γ : Set ℂ} {f g : Chart Γ} {h : Angle ≃ₜ Angle}
    (hw : ∀ x, g x = f (h x))
    (ha : ∃ A : Set Angle, MeasurableSet A ∧ volume Aᶜ = 0 ∧ volume (h '' A) = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    μH[s] (Γ ∩ Thick (side f) s ∩ Thick (side g) s) = 0 := by
  obtain ⟨A,_,h1,h2⟩ := ha
  have hL := null_thick hs ((trace_image hw A).1.trans h2)
  have hR := null_thick hs ((trace_image hw Aᶜ).2.trans h1)
  apply measure_mono_null _ (measure_union_null hL hR)
  rintro z ⟨⟨hz,hf⟩,hg⟩
  obtain ⟨x,hx⟩ := g.surjective ⟨z,hz⟩
  have e : traceMap g x = z := congrArg Subtype.val hx
  by_cases hmem : x ∈ A
  · exact Or.inl ⟨⟨x,hmem,e⟩,hf⟩
  · exact Or.inr ⟨⟨x,hmem,e⟩,hg⟩

end Welding

open Welding

theorem OMA.solution : type_of% @OMA.S_mo_455560.main := by
  intro Γ f g h hw
  refine ⟨fun t K δ ht hK hδ => disk_iff hw ht hK hδ, ?_, ?_, ?_⟩
  · intro p D hp hD ht hsum a b s _ hab hs he
    exact endpoint hw hp hD ht hsum hab hs he
  · intro p C hp hc ht a b _ hab
    exact joint_estimate hw hp hc ht hab
  · intro hsing s hs
    exact singular hw hsing hs
