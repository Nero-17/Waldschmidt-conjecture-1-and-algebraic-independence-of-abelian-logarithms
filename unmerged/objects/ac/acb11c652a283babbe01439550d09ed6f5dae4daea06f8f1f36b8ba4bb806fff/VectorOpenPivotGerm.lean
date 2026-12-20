import Q484.HeightFull.VectorOpenPivot
import Q484.HeightFull.VectorOpenH
import Q484.HeightFull.VectorOpenBasicEval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenPivotGerm {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (u : ℂ → A.pointsOver ℂ) {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    (a₄ a₆ : K) :
    ∃ s w h : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ h 0 ∧
      s 0 = 0 ∧ w 0 = 0 ∧ h 0 = 1 ∧
      (∀ z, h z = 1 - algebraMap K ℂ a₄*s z*w z - algebraMap K ℂ a₆*w z^2) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 ∧
        ∃ hy : (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
          ev (vectorOpenPoint A _ (u z) hy) (-vectorOpenPivotRatio e 0) = s z ∧
          ev (vectorOpenPoint A _ (u z) hy) (-vectorOpenPivotRatio e 2) = w z := by
  obtain ⟨s,w,h,hs,hw,hh,es,ew,eh,eq,nz,reg⟩ :=
    vectorOpenH d simple (algebraMap K ℂ a₄) (algebraMap K ℂ a₆)
  refine ⟨s,w,h,hs,hw,hh,es,ew,eh,eq,?_⟩
  filter_upwards [nz,eventually_nhdsWithin_iff.mp (reg.and near)] with z hn hz
  refine ⟨hn,?_⟩
  have aux (t : ℂ) (hy : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1) (j : Fin 3) :=
    vectorOpenPivot e _ (u t) (vectorOpenPoint_fac A _ (u t) hy) hy j
  by_cases he : z = 0
  · subst z
    refine ⟨h₀,?_⟩
    rw [aux 0 h₀,aux 0 h₀,p₀,es,ew]
    simp
  obtain ⟨⟨ny,ex,ey,_⟩,hp⟩ := hz he
  obtain ⟨hy,hr⟩ := hp ny
  refine ⟨hy,?_⟩
  rw [aux z hy,aux z hy,hr,ex,ey]
  simp [neg_div]

#print axioms vectorOpenPivotGerm
end Q484.HeightFull
