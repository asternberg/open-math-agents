import OMAStatements.S_mo_487672

namespace OMA.S_mo_487672
noncomputable section
open PowerSeries Matrix
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K) {r : ℕ} {α : K}

lemma plus (n m : ℕ) (x : S K) : tau σ (n+m) x = tau σ n (tau σ m x) := by
  apply PowerSeries.ext
  intro i
  simp only [tau,coeff_map,pow_add]
  rfl

lemma start (x : S K) : tau σ 0 x = x := by
  apply PowerSeries.ext
  intro i
  rw [tau,coeff_map,pow_zero]
  rfl

lemma same {x : S K} : fixed σ x ↔ tau σ 1 x = x := by
  constructor
  · intro h
    apply PowerSeries.ext
    intro n
    rw [tau,coeff_map,pow_one,h]
  · intro h n
    have e := congrArg (coeff n) h
    rwa [tau,coeff_map,pow_one] at e

lemma stays {x : S K} (h : fixed σ x) (n : ℕ) : tau σ n x = x := by
  induction n with
  | zero => exact start _ _
  | succ n ih => rw [plus,(same _).mp h,ih]

lemma desc (x : S K) : x ∈ tate σ r α ↔ phi σ r α x = X*x := by
  unfold tate phi
  constructor
  · rintro ⟨h0,hn⟩
    apply PowerSeries.ext
    rintro (_|n)
    · rw [map_add,coeff_C_mul,coeff_zero_X_mul,tau,coeff_map,add_comm]
      exact h0
    · rw [map_add,coeff_C_mul,coeff_succ_X_mul,tau,coeff_map,add_comm]
      exact hn n
  · intro e
    constructor
    · have h := congrArg (coeff 0) e
      rwa [map_add,coeff_C_mul,coeff_zero_X_mul,tau,coeff_map,add_comm] at h
    · intro n
      have h := congrArg (coeff (n+1)) e
      rwa [map_add,coeff_C_mul,coeff_succ_X_mul,tau,coeff_map,add_comm] at h

lemma belongs (x : S K) : x ∈ tate σ r α ↔ tau σ r x = (X-C α)*x := by
  rw [desc,phi,sub_mul,eq_sub_iff_add_eq,add_comm]

lemma blocks (hr : 0 < r) (x : S K) (h : x ∈ tate σ r α) (i : ℕ) :
    tau σ i x =
      (∏ m ∈ Finset.range (i/r), (X - C ((σ^(i%r+r*m)) α))) * tau σ (i%r) x := by
  by_cases l : i < r
  · simp [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]
  let j := i-r
  have e : i = j+r := (Nat.sub_add_cancel (by omega)).symm
  have ih := blocks hr x h j
  rw [e,Nat.add_mod_right,Nat.add_div_right _ hr,Finset.prod_range_succ,Nat.mod_add_div,
    plus,(belongs σ x).mp h,map_mul,map_sub]
  rw [show tau σ j X = X from PowerSeries.map_X _,show tau σ j (C α) = C ((σ^j) α)
    from PowerSeries.map_C _ _,ih]
  ring
termination_by i
decreasing_by omega

lemma expansion (hr : 0 < r) {x : S K} (hx : x ∈ tate σ r α) (i : ℕ) :
    (∑ j : Fin r, shift σ α r i j * tau σ j.val x) = tau σ i x := by
  let l : Fin r := ⟨i%r,Nat.mod_lt i hr⟩
  rw [Finset.sum_eq_single l]
  · rw [shift,if_pos (show i%r=l.val from rfl)]
    exact (blocks σ hr x hx i).symm
  · intro j _ hj
    rw [shift,if_neg (show i%r ≠ j.val from fun e => hj (Fin.ext e.symm)),zero_mul]
  · simp
end
end OMA.S_mo_487672

namespace OMA.S_mo_487672
noncomputable section
open Matrix PowerSeries
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K) {q r : ℕ} {α : K}

def moore (w : Fin r → S K) : Mat r K := of fun i j => tau σ i.val (w j)

lemma qpower (hs : ∀ a, σ a = a^q) (i : ℕ) (x : K) : (σ^i) x = x^(q^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,pow_one]; rfl
  | succ i ih =>
    rw [pow_succ',pow_succ,pow_mul]
    change σ ((σ^i) x) = _
    rw [hs,ih]

lemma division [IsAlgClosed K] {N : ℕ} (hN : 1<N) (a b : K) :
    ∃ y : K, y^N+a*y=b := by
  let f : Polynomial K := Polynomial.X^N-(Polynomial.C (-a)*Polynomial.X+Polynomial.C b)
  have d : f.natDegree = N := by
    have l : (Polynomial.C (-a)*Polynomial.X+Polynomial.C b).natDegree ≤ 1 :=
      Polynomial.natDegree_linear_le
    unfold f
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow];exact l.trans_lt hN),
      Polynomial.natDegree_X_pow]
  have nz : f ≠ 0 := by intro h;rw [h,Polynomial.natDegree_zero] at d;omega
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree nz,d];exact_mod_cast (show N≠0 by omega))
  simp [Polynomial.IsRoot.def,f] at hy
  exact ⟨y,by linear_combination hy⟩

lemma unitSol [IsAlgClosed K] (hq : 1 < q) (hr : 2 ≤ r) (hs : ∀ a, σ a = a^q)
    (ha : α ≠ 0) : ∃ x : S K, x ∈ tate σ r α ∧ IsUnit x := by
  have hm := one_lt_pow₀ hq (show r ≠ 0 by omega)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-α) (by omega : 0 < q^r-1)
  have ne : t≠0 := by
    intro h
    rw [h,zero_pow (by omega)] at ht
    exact ha (by simpa using ht.symm)
  choose lift step using division hm α
  let seq (i : ℕ) : K := Nat.rec (motive:=fun _ => K) t (fun _ z => lift z) i
  refine ⟨mk seq,?_,?_⟩
  · constructor
    · rw [coeff_mk,qpower σ hs]
      change t^(q^r)+α*t=0
      have e : t^(q^r) = -α*t := by
        rw [←ht,←pow_succ,Nat.sub_add_cancel hm.le]
      rw [e];ring
    · intro n
      rw [coeff_mk,coeff_mk,qpower σ hs]
      exact step (seq n)
  · rw [isUnit_iff_constantCoeff,←coeff_zero_eq_constantCoeff_apply,coeff_mk,isUnit_iff_ne_zero]
    exact ne

lemma constants [IsAlgClosed K] (hq : 1 < q) (hr : 2 ≤ r) (hk : (q:K)=0) (hs : ∀ a, σ a = a^q) :
    ∃ b : K, (σ^r) b = b ∧ Function.Injective (fun i : Fin r => (σ^i.val) b) := by
  have hm := one_lt_pow₀ hq (show r ≠ 0 by omega)
  have : NeZero (↑(q^r-1:ℕ) : K) := by
    constructor; rw [Nat.cast_sub hm.le,Nat.cast_pow,hk,zero_pow (by omega : r≠0),Nat.cast_one];simp
  obtain ⟨b,hb⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (q^r-1)
  have small (i : Fin r) : q^i.val < q^r-1 := by
    have gt := Nat.pow_le_pow_right (by omega : 0<q) (show i.val+1≤r by omega)
    rw [pow_succ] at gt
    by_cases e : i.val=0
    · have big := Nat.pow_le_pow_right (by omega : 0<q) hr
      rw [e,pow_zero]
      have : 2^2 ≤ q^2 := Nat.pow_le_pow_left hq 2
      omega
    have h := one_lt_pow₀ hq e
    have le : q^i.val*2 ≤ q^i.val*q := Nat.mul_le_mul_left _ hq
    omega
  refine ⟨b,?_,?_⟩
  · rw [qpower σ hs]
    calc
      _ = b^(q^r-1)*b := by rw [←pow_succ,Nat.sub_add_cancel hm.le]
      _ = b := by rw [hb.pow_eq_one,one_mul]
  intro i j e
  simp only [qpower σ hs] at e
  exact Fin.ext ((Nat.pow_right_injective hq) (hb.pow_inj (small i) (small j) e))

lemma independent [IsAlgClosed K] (hq : 1<q) (hr : 2≤r) (hk : (q:K)=0) (hs : ∀ a, σ a=a^q)
    (ha : α≠0) : ∃ w : Fin r → S K, (∀ j, w j ∈ tate σ r α) ∧ IsUnit (moore σ w) := by
  obtain ⟨x,hx,nx⟩ := unitSol σ hq hr hs ha
  obtain ⟨b,hb,inj⟩ := constants σ hq hr hk hs
  let w := fun j : Fin r => x * C (b^j.val)
  refine ⟨w,?_,?_⟩
  · intro j
    rw [belongs]
    unfold w
    rw [map_mul,(belongs σ x).mp hx,tau,map_C,map_pow,hb,mul_assoc]
  · let v := fun i : Fin r => (σ^i.val) b
    have eq : moore σ w = of (fun i j : Fin r =>
        tau σ i.val x * (C : K →+* S K).mapMatrix (vandermonde v) i j) := by
      ext i j
      simp [moore,tau,w,map_C,RingHom.mapMatrix_apply,v,vandermonde_apply]
    rw [eq,Matrix.isUnit_iff_isUnit_det,det_mul_column,← RingHom.map_det]
    apply IsUnit.mul
    · rw [IsUnit.prod_univ_iff]; exact fun i => nx.map (tau σ i.val)
    · exact
      ((isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj)).map C)
end
end OMA.S_mo_487672

namespace OMA.S_mo_487672
noncomputable section
open PowerSeries Matrix
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K) {r : ℕ} {α : K}

def vec (r : ℕ) (x : S K) : Fin r → S K := fun i => tau σ i.val x

lemma toRows (w : Fin r → S K) (a : Fin r → S K) (x : S K)
    (f : ∀ j, fixed σ (a j)) (sum : ∑ j, w j * a j = x) :
    moore σ w *ᵥ a = vec σ r x := by
  funext i
  rw [←sum]
  simp only [vec,map_sum,map_mul,mulVec,dotProduct,moore,of_apply]
  exact Finset.sum_congr rfl (fun j _ => by rw [stays σ (f j)])

lemma fromRows (hr : 0<r) (ha : α≠0) (w : Fin r → S K)
    (hw : ∀ j, w j ∈ tate σ r α) (iw : IsUnit (moore σ w))
    (x : S K) (hx : x ∈ tate σ r α) (a : Fin r → S K)
    (sol : moore σ w *ᵥ a = vec σ r x) :
    (∀ j, fixed σ (a j)) ∧ ∑ j, w j * a j = x := by
  have eq (i : ℕ) (hi : i<r) : ∑ j, tau σ i (w j) * a j = tau σ i x :=
    congrFun sol ⟨i,hi⟩
  have next (n : ℕ) (hn : n<r) :
      ∑ j, tau σ (n+1) (w j) * tau σ 1 (a j) = tau σ (n+1) x := by
    have e := congrArg (tau σ 1) (eq n hn)
    rw [map_sum] at e
    simp only [show n+1=1+n by omega,plus,map_mul] at e ⊢
    exact e
  have zero : ∑ j, tau σ 0 (w j) * tau σ 1 (a j) = tau σ 0 x := by
    have e := next (r-1) (by omega)
    rw [Nat.sub_add_cancel hr] at e
    have we (j) := (belongs σ _).mp (hw j)
    have ne : (X : S K)-C α ≠ 0 := by
      intro h
      have he := congrArg PowerSeries.constantCoeff h
      simp [ha] at he
    simp only [we,(belongs σ _).mp hx,mul_assoc,← Finset.mul_sum] at e
    simpa only [start] using (mul_left_cancel₀ ne e)
  have sol' : moore σ w *ᵥ (fun j => tau σ 1 (a j)) = vec σ r x := by
    funext i
    change ∑ j, tau σ i.val (w j) * tau σ 1 (a j) = tau σ i.val x
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => exact zero
    | succ n => exact next n (by omega)
  have ag := Matrix.mulVec_injective_of_isUnit iw (sol'.trans sol.symm)
  exact ⟨fun j => (same σ).mpr (congrFun ag j),by simpa only [start] using eq 0 hr⟩

lemma makeBasis (hr : 0<r) (ha : α≠0) (w : Fin r → S K)
    (hw : ∀ j, w j ∈ tate σ r α) (iw : IsUnit (moore σ w)) : basis σ α w := by
  refine ⟨hw,?_⟩
  intro x hx
  obtain ⟨a,he⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr iw (vec σ r x)
  exact ⟨a,fromRows σ hr ha w hw iw x hx a he,
    fun b hb => Matrix.mulVec_injective_of_isUnit iw
      ((toRows σ w b x hb.1 hb.2).trans he.symm)⟩

lemma allDet (v w : Fin r → S K) (hv : basis σ α v) (hw : ∀ j, w j ∈ tate σ r α)
    (iw : IsUnit (moore σ w)) : (moore σ v).det ≠ 0 := by
  choose a ha using fun j => (hv.2 _ (hw j)).exists
  let D := of fun i j => a j i
  have e : moore σ w = moore σ v * D := by
    apply Matrix.ext;intro i j
    exact (congrFun (toRows σ v (a j) (w j) (ha j).1 (ha j).2) i).symm
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp iw).ne_zero
  rw [e,det_mul] at nz
  exact left_ne_zero_of_mul nz
end
end OMA.S_mo_487672

namespace OMA.S_mo_487672
noncomputable section
open PowerSeries Matrix
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K) {r n : ℕ} {α : K}

lemma presentation {v : Fin r → S K} (hv : basis σ α v) (P : S K → S K)
    (hp : Set.MapsTo P (tate σ r α) (tate σ r α)) :
    ∃! A : Mat r K, represents σ v P A := by
  have h j := hv.2 (P (v j)) (hp (hv.1 j))
  choose a ha using fun i => (h i).exists
  refine ⟨of (fun i j => a j i),⟨fun i j => (ha j).1 i,fun j => (ha j).2.symm⟩,?_⟩
  intro A hA
  apply Matrix.ext
  intro i j
  have eq : (fun k => A k j) = a j :=
    (h j).unique ⟨fun k => hA.1 k j,(hA.2 j).symm⟩ (ha j)
  exact congrFun eq i

lemma applyFormula (hr : 0<r) (d : Fin n → ℕ) (b : Fin n → S K)
    {x : S K} (h : x ∈ tate σ r α) (i : Fin r) :
    ∑ j, formula σ α r d b i j * tau σ j.val x =
      tau σ i.val (act σ d b x) := by
  simp only [formula,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm,act,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [mul_assoc,← Finset.mul_sum,map_mul]
  rw [expansion σ hr h,plus]

lemma determinant (hr : 0<r) {v : Fin r → S K}
    (hv : ∀ j, v j ∈ tate σ r α) (nz : (moore σ v).det ≠ 0)
    (d : Fin n → ℕ) (b : Fin n → S K) {A : Mat r K}
    (hA : represents σ v (act σ d b) A) : A.det = (formula σ α r d b).det := by
  have e : moore σ v * A = formula σ α r d b * moore σ v := by
    apply Matrix.ext
    intro i j
    have h := toRows σ v (fun k => A k j) _ (fun k => hA.1 k j) (hA.2 j).symm
    exact (congrFun h i).trans (applyFormula σ hr d b (hv j) i).symm
  have he := congrArg Matrix.det e
  rw [det_mul,det_mul,mul_comm] at he
  exact mul_right_cancel₀ nz he

lemma tauClosed {x : S K} (hx : x ∈ tate σ r α) {ℓ : ℕ} (h : (σ^ℓ) α = α) :
    tau σ ℓ x ∈ tate σ r α := by
  rw [belongs,← plus,add_comm,plus,(belongs σ x).mp hx,map_mul,map_sub]
  rw [show tau σ ℓ X = X from PowerSeries.map_X _,
    show tau σ ℓ (C α) = C ((σ^ℓ) α) from PowerSeries.map_C _ _,h]

lemma scaleClosed {x b : S K} (hx : x ∈ tate σ r α) (hb : tau σ r b = b) :
    b*x ∈ tate σ r α := by
  rw [belongs,map_mul,hb,(belongs σ x).mp hx,mul_left_comm]

lemma addClosed {x y : S K} (hx : x ∈ tate σ r α) (hy : y ∈ tate σ r α) :
    x+y ∈ tate σ r α := by
  rw [belongs,map_add,(belongs σ x).mp hx,(belongs σ y).mp hy,mul_add]

lemma specialize {x : S K} (hx : x ∈ tate σ r α) (ℓ : ℕ) (μ lam : K)
    (h : (σ^ℓ) α = α) (hm : (σ^r) μ = μ) (hl : (σ^r) lam = lam) :
    special σ r ℓ α μ lam x ∈ tate σ r α ∧
    special σ r ℓ α μ lam x = act σ ![0,ℓ,2*ℓ] ![C lam,X*C μ,X^2+1] x := by
  have h2 : (σ^(2*ℓ)) α = α := by
    rw [two_mul,pow_add]
    change (σ^ℓ) ((σ^ℓ) α) = _
    rw [h,h]
  have h1 := scaleClosed σ (tauClosed σ hx h)
    (show tau σ r (C μ) = C μ by rw [tau,map_C,hm])
  have h3 := tauClosed σ hx h2
  have hc : tau σ r X = X := PowerSeries.map_X _
  have h4 := scaleClosed σ h3 hc
  rw [special,(desc σ _).mp h1,(desc σ _).mp h3,(desc σ _).mp h4]
  constructor
  · exact addClosed σ (addClosed σ (scaleClosed σ hx
      (by rw [tau,map_C,hl])) (scaleClosed σ h1 hc)) (addClosed σ (scaleClosed σ h4 hc) h3)
  · simp [act,Fin.sum_univ_succ,start]
    ring
end
end OMA.S_mo_487672

namespace OMA.S_mo_487672
noncomputable section
open PowerSeries
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K) {r n : ℕ} {α : K}

lemma commute (d : Fin n → ℕ) (a : Fin n → K)
    (h : ∀ z, additive σ d a (α*z + (σ^r) z) =
      α * additive σ d a z + (σ^r) (additive σ d a z)) :
    Set.MapsTo (act σ d (fun j => C (a j))) (tate σ r α) (tate σ r α) := by
  intro x hx
  have co i : coeff i (act σ d (fun j => C (a j)) x) = additive σ d a (coeff i x) := by
    simp only [act,map_sum,coeff_C_mul,tau,coeff_map,additive]
  constructor
  · rw [co,add_comm,←h,add_comm,hx.1]
    simp [additive]
  · intro i
    rw [co,co,add_comm,←h,add_comm,hx.2]

lemma coord {v : Fin r → S K} (d : Fin n → ℕ) (b : Fin n → S K) (a : Fin r → S K)
    (h : ∀ j, fixed σ (a j)) :
    act σ d b (∑ j, v j * a j) = ∑ j, act σ d b (v j) * a j := by
  simp only [act,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by rw [stays σ (h j)]
end
end OMA.S_mo_487672

open OMA.S_mo_487672 PowerSeries
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_487672.main := by
  intro K _ _ q r hq hr hk σ hs α ha
  have h : 0<r := by omega
  obtain ⟨w,hw,iw⟩ := independent σ hq hr hk hs ha
  refine ⟨⟨w,makeBasis σ h ha w hw iw⟩,?_⟩
  intro v hv
  have nz := allDet σ v w hv hw iw
  refine ⟨?_,fun _ d a hc => commute σ d a hc,fun _ d b a h' => coord σ d b a h',?_⟩
  · intro n d b hp
    exact ⟨presentation σ hv _ hp,fun A e => determinant σ h hv.1 nz d b e⟩
  · intro l μ lam hl hm hz
    have spec x (hx : x ∈ tate σ r α) := specialize σ hx l μ lam hl hm hz
    refine ⟨presentation σ hv _ (fun {x} hx => (spec x hx).1),?_⟩
    intro A eq
    apply determinant σ h hv.1 nz
    exact ⟨eq.1,fun j => (spec (v j) (hv.1 j)).2.symm.trans (eq.2 j)⟩
