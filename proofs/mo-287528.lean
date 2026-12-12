import OMAStatements.S_mo_287528
import Mathlib

namespace OMA.S_mo_287528
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n r d : ℕ}
variable (x : Fin n → R) (g : Forms K n r d) (c : Coeff K n r)

lemma cut_iff (H F : W K n r) :
    F ∈ cut x g H ↔ ∃ Q, graph x g F = graph x g H * graph x g Q := by
  unfold cut
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨a,?_⟩
    rw [map_add,RingHom.mem_ker.mp hy,zero_add,map_mul]
  · rintro ⟨Q,hQ⟩
    refine ⟨F-H*Q,RingHom.mem_ker.mpr ?_,H*Q,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), sub_add_cancel _ _⟩
    rw [map_sub,map_mul,hQ,sub_self]

lemma scaling (j : Fin r) (t : R) :
    aeval (fun i => x i * t) (gen g j) = t ^ d * aeval x (gen g j) := by
  simp only [gen,map_sum,map_mul,map_prod,aeval_C,aeval_X,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma chart (j : Fin r) (f : MvPolynomial (Fin n) K) :
    graph x g (column j f) = aeval (fun i => x i * aeval x (gen g j)) f := by
  unfold graph column
  rw [aeval_rename]
  rfl

lemma gate_power (j : Fin r) :
    graph x g (gate g j) = aeval x (gen g j) ^ (d+1) := by
  rw [gate,chart,scaling,pow_succ]

lemma linear_map : graph x g (linear c) = aeval x (equation g c) := by
  simp only [graph,linear,equation,map_sum,map_mul,aeval_C,aeval_X,mul_assoc]

lemma divided (j : Fin r) : graph x g (column j (equation g c)) =
    graph x g (gate g j) * graph x g (linear c) := by
  rw [chart,gate_power,linear_map]
  simp only [equation,map_sum,map_mul,aeval_C,aeval_X,scaling,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [pow_succ]
  ring

lemma clear (j : Fin r) (h : ∀ F : W K n r, gate g j * F ∈ cut x g (linear c) →
    F ∈ cut x g (linear c)) (F : W K n r) (m : ℕ)
    (u : gate g j ^ m * F ∈ cut x g (linear c)) : F ∈ cut x g (linear c) := by
  induction m with
  | zero => simpa using u
  | succ m ih =>
    apply ih
    apply h
    rwa [pow_succ',mul_assoc] at u

end OMA.S_mo_287528
open OMA.S_mo_287528 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_287528.main := by
  intro K R _ _ _ _ n r d _ x g c h reg
  refine ⟨?_,fun j => ?_,?_,?_,?_⟩
  · intro i₀ j₀
    constructor
    · intro w h1
      constructor
      · intro a i j
        simpa only [h1,mul_one] using a i i₀ j j₀
      · intro a i k j l
        rw [a i j,a k l,a i l,a k j]
        ring
    · intro a b ha hb
      simp [ha,hb]
  · rw [gate_power]
    simp
  · unfold linear
    exact IsHomogeneous.sum _ _ _ fun a _ =>
      (isHomogeneous_C _ (c a)).mul (isHomogeneous_X _ _)
  · rw [linear_map]
    exact h
  ext F
  change (∀ j : Fin r, ∃ m : ℕ, gate g j ^ m * F ∈ cut x g (column j (equation g c))) ↔
    F ∈ cut x g (linear c)
  constructor
  · obtain ⟨j,hj⟩ := reg
    intro a
    obtain ⟨m,hm⟩ := a j
    obtain ⟨Q,hQ⟩ := (cut_iff _ _ _ _).mp hm
    apply clear x g c j hj F m
    rw [cut_iff]
    refine ⟨gate g j * Q,?_⟩
    rw [hQ,divided,map_mul]
    ring
  · intro a j
    obtain ⟨Q,hQ⟩ := (cut_iff _ _ _ _).mp a
    refine ⟨1,(cut_iff _ _ _ _).mpr ⟨Q,?_⟩⟩
    rw [pow_one,map_mul,hQ,divided,mul_assoc]
