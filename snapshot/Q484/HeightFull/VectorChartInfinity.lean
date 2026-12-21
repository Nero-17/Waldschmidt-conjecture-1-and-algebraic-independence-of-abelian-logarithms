import Q484.HeightFull.VectorChordCharts
import Q484.HeightFull.VectorChordAnalytic
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (u : ℂ →+ A.pointsOver ℂ)

theorem vectorChartInfinity {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (r : ℂ → E.ambientPoints ℂ)
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    (lift : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      r t = sectionValueAt E e s 1 (u t) h) :
    VectorChartAt E e s u 1 r 0 := by
  obtain ⟨x,y,hx,hy,x₀,y₀,ev⟩ := vectorChordInfinity d simple
  refine ⟨fun t => ![2 * x t,1,2 * y t],?_,?_⟩
  · intro j
    fin_cases j
    · exact analyticAt_const.mul hx
    · exact analyticAt_const
    · exact analyticAt_const.mul hy
  · filter_upwards [lift,eventually_nhdsWithin_iff.mp (ev.and near)] with t ht he
    by_cases h : t = 0
    · subst t
      exact ⟨h₀,ht h₀,by rw [p₀,x₀,y₀,mul_zero]⟩
    obtain ⟨⟨hn,ex,ey⟩,hp⟩ := he h
    obtain ⟨hm,hp⟩ := hp hn
    exact ⟨hm,ht hm,by rw [hp,ex,ey,← mul_div_assoc,← mul_div_assoc,mul_one]⟩

#print axioms vectorChartInfinity
end Q484.HeightFull
