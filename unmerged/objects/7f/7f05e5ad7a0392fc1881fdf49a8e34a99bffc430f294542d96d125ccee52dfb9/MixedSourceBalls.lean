import Q484.ChartPhysical.MixedSourceGenerators
import Q484.FourierCut.GridBalls
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

noncomputable def mixedSourceLift {n dim l : ℕ} {T V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (U₀ : V) (a : Option (Fin dim)) :
    (Fin l → ℂ) →L[ℂ] (Fin n → ℂ) :=
  let read : (Fin l → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj ((mixedDirectionIndex e ιe).symm (.inl ()))
  (ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (mixedBlock e (mixedDirectionIndex e ιe) a j)) +
    if a = none then read.smulRight (basis.symm U₀) else 0

theorem mixedSourceLift_apply {n dim l : ℕ} {T V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (U₀ : V) (a : Option (Fin dim)) (y : Fin l → ℂ) :
    basis (mixedSourceLift e ιe basis U₀ a y) =
      basis (y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
        if a = none then y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0 := by
  by_cases ha : a = none
  · simp only [mixedSourceLift, if_pos ha, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  · simp only [mixedSourceLift, if_neg ha, add_zero]
    rfl

theorem mixed_source_balls
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n dim l : ℕ} {σ T : Type} [Fintype σ]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (B : ℝ) (r : ℕ), 2 ≤ B ∧
    ∀ (eta : ℝ) (S : Set (Fin l → ℝ)),
      0 < eta → eta ≤ 1 →
      (∀ y ∈ S, ∀ j, eta ≤ y j ∧ y j ≤ 1 - eta) →
      (∀ y ∈ S, ∀ a : Option (Fin dim), eta ≤ projectiveNorm (projectPoint E f
        (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
          if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) i) →
      generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U₀ C) S eta
        (eta / (2 * B)) (B * (eta ^ r)⁻¹) := by
  classical
  have hd : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (ιe.symm (.inl ())).isLt
  let lift := mixedSourceLift e ιe basis U₀
  choose B r hB hb using fun a => projective_chart_balls hexp basis.symm 0
    (lift a) hd (E.projection.left ≫ f) i C hC
  obtain ⟨Umax,hT⟩ := (Set.finite_range B).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range r).bddAbove
  let L := max 2 Umax
  have hL : 2 ≤ L := le_max_left _ _
  have hL' : 0 < L := by linarith
  refine ⟨L,s,hL,?_⟩
  intro eta S heta hle hbox hf x hx
  have hmem : x ∈ S := by
    by_contra hn
    exact heta.not_ge (hx.le.trans (Metric.infDist_zero_of_mem (show x ∈ Sᶜ from hn)).le)
  have hg (a : Option (Fin dim)) :
      (∀ l, AnalyticOnNhd ℂ (fun y => chartCoordinates (E := E) exp basis.symm C 0
        (lift a) y l)
          (Metric.closedBall (complexify x) (eta / (2 * B a)))) ∧
      ∀ y ∈ Metric.closedBall (complexify x) (eta / (2 * B a)), ∀ l,
        ‖chartCoordinates (E := E) exp basis.symm C 0 (lift a) y l‖ ≤
          B a * (eta ^ r a)⁻¹ := by
    obtain ⟨_,_,hballs⟩ := hb a eta eta heta heta hle
    apply hballs x
    have hn : (siteDomain eta (fun _ : Fin 1 => {y |
        projectiveNorm ((0 + exp (basis.symm.symm (lift a
          (complexify y)))).toMul.left ≫ E.projection.left ≫ f) i < eta}))ᶜ.Nonempty := by
      exact ⟨0, fun h0 => heta.not_ge (h0.1 ⟨0,hd⟩).1⟩
    apply hx.trans_le
    apply (Metric.le_infDist hn).mpr
    intro y hy
    apply Metric.infDist_le_dist_of_mem
    intro hys
    apply hy
    refine ⟨hbox y hys, fun _ => ?_⟩
    simp only [Set.mem_ofPred_eq, zero_add, not_lt]
    rw [LinearEquiv.symm_symm]
    change eta ≤ projectiveNorm (projectPoint E f (exp (basis (mixedSourceLift e ιe basis U₀ a (complexify y))))) i
    rw [mixedSourceLift_apply]
    exact hf y hys a
  have hBL (a) : B a ≤ L := (hT (Set.mem_range_self a)).trans (le_max_right _ _)
  have hr (a) : eta / (2 * L) ≤ eta / (2 * B a) := by
    have hp := zero_lt_one.trans_le (hB a)
    exact div_le_div_of_nonneg_left heta.le (by positivity)
      (mul_le_mul_of_nonneg_left (hBL a) (by norm_num))
  have hsec (j : Option (Fin dim)) (v : σ) (y : Fin l → ℂ) :
      mixedSourceGenerators (E := E) e ιe exp basis U₀ C y (.inr (j,v)) =
        chartCoordinates (E := E) exp basis.symm C 0 (lift j) y v := by
    change sectionAt C (C.coord v) (exp (basis (y ∘ mixedBlock e (mixedDirectionIndex e ιe) j) +
      if j = none then y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0)) = _
    rw [← mixedSourceLift_apply e ιe basis U₀ j y]
    rw [← zero_add (exp (basis (lift j y)))]
    unfold chartCoordinates sectionAt
    rw [LinearEquiv.symm_symm]
    split <;> rfl
  constructor
  · intro z y hy
    cases z with
    | inl v =>
      let proj : (Fin l → ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj ((mixedDirectionIndex e ιe).symm (.inl ()))
      exact proj.analyticAt y
    | inr ai =>
      rcases ai with ⟨j,v⟩
      simp only [hsec]
      exact (hg j).1 v y (Metric.closedBall_subset_closedBall (hr j) hy)
  · intro y hy z
    cases z with
    | inl v =>
      let l := (mixedDirectionIndex e ιe).symm (.inl ())
      have hdist : dist (y l) (x l : ℂ) ≤ eta / (2 * L) :=
        (dist_pi_le_iff (by positivity : 0 ≤ eta / (2 * L))).mp (Metric.mem_closedBall.mp hy) l
      have hrad : eta / (2 * L) ≤ eta := div_le_self heta.le (by linarith)
      have hw : 1 ≤ (eta ^ s)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_one₀ heta.le hle
      change ‖y l‖ ≤ _
      have hdiff := norm_sub_norm_le (y l) (x l : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (heta.le.trans (hbox x hmem l).1)] at hdiff
      rw [dist_eq_norm] at hdist
      refine le_trans ?_ (le_mul_of_one_le_right hL'.le hw)
      linarith only [hdiff, hdist, hrad, (hbox x hmem l).2, hL]
    | inr ai =>
      rw [show mixedSourceGenerators (E := E) e ιe exp basis U₀ C y (.inr ai) = _ from hsec ai.1 ai.2 y]
      refine ((hg ai.1).2 y (Metric.closedBall_subset_closedBall (hr ai.1) hy) ai.2).trans ?_
      exact mul_le_mul (hBL ai.1) (by
        rw [← one_div, ← one_div (eta ^ s)]
        exact one_div_le_one_div_of_le (pow_pos heta s)
          (pow_le_pow_of_le_one heta.le hle (hs (Set.mem_range_self ai.1)))) (by positivity) hL'.le

end Q484.ChartPhysical



