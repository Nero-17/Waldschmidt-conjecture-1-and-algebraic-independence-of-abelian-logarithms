import Q484.HeightFull.VectorOpenPivotGerm
import Q484.HeightFull.VectorOpenBasicEval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenNear {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (l : ℂ →+ A.pointsOver ℂ) {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t])
    (a₄ a₆ : K) {V : A.variety.left.Opens} (hV : V ≤ e ⁻¹ᵁ U K 1)
    (h : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left, ⊤))
    (eh : h = 1 - algebraMap K _ a₄ * (-vectorOpenPivotRatio e 0) * (-vectorOpenPivotRatio e 2)
      - algebraMap K _ a₆ * (-vectorOpenPivotRatio e 2)^2)
    (eV : V = (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen h)) :
    (∀ᶠ z in 𝓝 (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hv,
      ev (vectorOpenPoint A V (l z) hv) ((vectorOpenLE A hV).left.appTop (-vectorOpenPivotRatio e 0)) =
        -2 * X z / Y z := by
  obtain ⟨s,w,H,_,_,_,_,_,_,eq,reg⟩ := vectorOpenPivotGerm e l d simple h₀ p₀ near a₄ a₆
  constructor
  · filter_upwards [reg] with z hz
    obtain ⟨hn,hy,hs,hw⟩ := hz
    apply (vectorOpenBasicEval A _ V h eV (l z) hy).mp
    rw [eh,map_sub,map_sub,map_one,map_mul,map_mul,map_mul,map_pow,
      AlgHom.commutes,AlgHom.commutes,hs,hw,← eq]
    exact hn
  · filter_upwards [near,vectorOpenH_ne d simple (algebraMap K ℂ a₄) (algebraMap K ℂ a₆)]
      with z hz hn
    intro hv
    obtain ⟨hy,hp⟩ := hz hn.1
    change ev (vectorOpenPoint A V (l z) hv ≫ vectorOpenLE A hV) (-vectorOpenPivotRatio e 0) = _
    rw [vectorOpenPoint_le,vectorOpenPivot e _ (l z) (vectorOpenPoint_fac A _ (l z) (hV hv)) hy,
      hp]
    simp [neg_div]

#print axioms vectorOpenNear
end Q484.HeightFull
