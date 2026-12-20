import Q484.ChartPhysical.MixedSourceBalls
import Q484.Readout.GridCenters

open CategoryTheory AlgebraicGeometry Filter Metric
open scoped CategoryTheory.MonObj Topology TensorProduct NNReal
namespace Q484.ChartPhysical
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed Q484.Scales Q484.PositiveSection MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra sectionAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem mixed_site_lipschitz
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n dim l : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) :
    ∃ B : ℝ, ∀ (a : Option (Fin dim)) (x y : Fin l → ℂ), ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      let p := fun z : Fin l → ℂ => exp (basis (z ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
        if a = none then z ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0)
      projectiveNorm (projectPoint E f (p x)) i - projectiveNorm (projectPoint E f (p y)) i ≤
        B * dist x y := by
  let lift := mixedSourceLift e ιe basis U₀
  let D := closedBall (0 : Fin l → ℂ) 2
  choose L hL using fun a => log_lipschitz hexp basis.symm f i
    ((isCompact_closedBall (0 : Fin l → ℂ) 2).image (lift a).continuous)
  let B := fun a => (L a : ℝ) * ‖lift a‖
  obtain ⟨b,hb⟩ := (Set.finite_range B).bddAbove
  refine ⟨b,?_⟩
  intro a x y hx hy p
  have hx' : x ∈ D := by simpa only [D,mem_closedBall,dist_zero_right] using hx
  have hy' : y ∈ D := by simpa only [D,mem_closedBall,dist_zero_right] using hy
  have hd := (hL a).dist_le_mul (lift a x) (Set.mem_image_of_mem _ hx')
    (lift a y) (Set.mem_image_of_mem _ hy')
  simp only [Real.dist_eq, LinearEquiv.symm_symm, lift, mixedSourceLift_apply] at hd
  refine (le_abs_self _).trans (hd.trans ?_)
  have hdist : dist (lift a x) (lift a y) ≤ ‖lift a‖ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (lift a).le_opNorm _
  refine (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ (L a : ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb (Set.mem_range_self a)) dist_nonneg

theorem mixed_source_frame
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n dim l r₀ : ℕ} {σ T : Type} [Fintype σ]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin r₀) K) (i : Fin r₀)
    (q : poly K i →ₐ[K] Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hq : ∀ r, q r = f.app (U K i) (chartEquiv K i r))
    (δ : Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (g : A.variety.left ⟶ space Idx K) (j : Idx)
    (hg : g ⁻¹ᵁ U K j = A.variety.left.basicOpen δ)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) (b : ℕ) :
    ∃ w : ℕ, ∀ᶠ k in atTop,
    let R := smoothR (m k)
    let eta := (R^b)⁻¹
    ∀ S : Set (Fin l → ℝ), 8 * eta ≤ 1 →
      (∀ y ∈ S, ∀ a, 8 * eta ≤ y a ∧ y a ≤ 1 - 8 * eta) →
      (∀ y ∈ S, ∀ a : Option (Fin dim), 8 * eta ≤ projectiveNorm (projectPoint E f
        (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
          if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) i) →
      (∀ y ∈ S, ∀ a : Option (Fin dim), 8 * eta ≤ projectiveNorm (projectPoint E g
        (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
          if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) j) →
      ∀ x, 8 * eta < Metric.infDist x Sᶜ →
      ∀ y ∈ closedBall (complexify x) (1 / R^(b+1)),
        ‖y‖ ≤ 2 ∧
        (∀ z, ‖mixedSourceGenerators (E := E) e ιe exp basis U₀ C y z‖ ≤ R^w) ∧
        (∀ z, AnalyticAt ℂ (fun t => mixedSourceGenerators (E := E) e ιe exp basis U₀ C t z) y) ∧
        ∀ a : Option (Fin dim),
          let p := exp (basis (y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
            if a = none then y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0)
          4 * eta ≤ projectiveNorm (projectPoint E f p) i ∧
          4 * eta ≤ projectiveNorm (projectPoint E g p) j ∧
          ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
            4 * eta ≤ ‖frame (fun l => q (X l))
              (ambientEval (f ⁻¹ᵁ U K i) (p.toMul ≫ E.projection)
                (A.variety.left.basicOpen_le δ hy))‖ := by
  have hC' : (E.projection.left ≫ g) ⁻¹ᵁ U K j ≤ C.U := by
    change E.projection.left ⁻¹ᵁ (g ⁻¹ᵁ U K j) ≤ C.U
    rw [hg]
    exact hC
  obtain ⟨B,r,hB,hballs⟩ := mixed_source_balls hexp e ιe basis U₀ g j C hC'
  obtain ⟨F,hF⟩ := mixed_site_lipschitz hexp e ιe basis U₀ f i
  obtain ⟨G,hG⟩ := mixed_site_lipschitz hexp e ιe basis U₀ g j
  have ht := smooth_top.comp h.m_top
  refine ⟨b*r+1,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop B),
    ht.eventually (eventually_ge_atTop F), ht.eventually (eventually_ge_atTop G)]
    with k hbr hfr hgr
  intro R eta S hle hbox hf hg' x hx y hy
  have hb : B ≤ R := hbr
  have hr : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr
  have he : 0 < eta := by unfold eta; positivity
  have hmem : x ∈ S := by
    by_contra hn
    exact (show 0 < 8 * eta by positivity).not_ge
      (hx.le.trans (Metric.infDist_zero_of_mem (show x ∈ Sᶜ from hn)).le)
  have hx1 : ‖complexify x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro a
    change ‖(x a : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg
      ((show 0 ≤ 8 * eta by positivity).trans (hbox x hmem a).1)]
    linarith [(hbox x hmem a).2]
  have hradius : R * (1 / R^(b+1)) = eta := by
    unfold eta
    rw [pow_succ]
    field_simp
  have hy' := mem_closedBall.mp hy
  have hdist : R * dist (complexify x) y ≤ eta := by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hy' hr0.le).trans_eq hradius
  have hy2 : ‖y‖ ≤ 2 := by

    have hsmall := (le_mul_of_one_le_left (show 0 ≤ dist (complexify x) y from dist_nonneg) hr).trans hdist
    linarith [norm_sub_norm_le y (complexify x), dist_eq_norm y (complexify x),
      dist_comm y (complexify x)]
  have hrho : 1 / R^(b+1) ≤ 8 * eta / (2 * B) := by
    apply (le_div_iff₀ (by linarith : 0 < 2 * B)).mpr
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 / R^(b+1) by positivity)]
  obtain ⟨ha,hu⟩ := hballs (8 * eta) S (by positivity) hle hbox hg' x hx
  refine ⟨hy2,?_,fun z => ha z y (closedBall_subset_closedBall hrho hy),?_⟩
  · intro z
    refine (hu y (closedBall_subset_closedBall hrho hy) z).trans ?_
    rw [pow_succ R (b*r), pow_mul, mul_comm _ R]
    refine mul_le_mul hb ?_ (by positivity) hr0.le
    have hm : eta ≤ 8 * eta := by linarith
    refine ((inv_le_inv₀ (pow_pos (by positivity : 0 < 8 * eta) r)
      (pow_pos he r)).mpr (pow_le_pow_left₀ he.le hm _)).trans ?_
    simp [eta]
  intro a p
  have hx2 : ‖complexify x‖ ≤ 2 := hx1.trans (by norm_num)
  have hd₁ := (hF a (complexify x) y hx2 hy2).trans
    ((mul_le_mul_of_nonneg_right (show F ≤ R from hfr) dist_nonneg).trans hdist)
  have hd₂ := (hG a (complexify x) y hx2 hy2).trans
    ((mul_le_mul_of_nonneg_right (show G ≤ R from hgr) dist_nonneg).trans hdist)
  have h₁ : 4 * eta ≤ projectiveNorm (projectPoint E f p) i := by
    dsimp only [p]
    linarith only [he,hd₁,hf x hmem a]
  have h₂ : 4 * eta ≤ projectiveNorm (projectPoint E g p) j := by
    dsimp only [p]
    linarith only [he,hd₂,hg' x hmem a]
  have hy₀ := projective_open_of_margin E g j hg p he h₂
  exact ⟨h₁,h₂,hy₀,h₁.trans_eq
    (projectiveFrame_eq E f i q hq p (A.variety.left.basicOpen_le δ hy₀)).symm⟩

end Q484.ChartPhysical


