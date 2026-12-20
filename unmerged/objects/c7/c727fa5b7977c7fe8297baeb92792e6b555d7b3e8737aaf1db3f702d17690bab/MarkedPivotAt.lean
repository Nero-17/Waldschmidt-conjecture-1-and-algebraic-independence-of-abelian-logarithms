import Q484.HeightFull.VectorChartAffine
import Q484.HeightFull.VectorChartInfinity
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000

theorem markedPivotAt {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (u : ℂ →+ A.pointsOver ℂ)
    {S H X Y ζ : ℂ → ℂ} (d : SlopeDisc S H X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    (x : ℂ) :
    ∃ a : Fin 3, ∃ g : ℂ → Fin 3 → ℂ,
      (∀ j, AnalyticAt ℂ (fun t => g t j) x) ∧
      ∀ᶠ t in 𝓝 x, ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K a,
        g t = pivotRatios e a (u t) h := by
  by_cases hz : S x = 0
  · obtain ⟨p,q,hp,hq,ep,eq,ev⟩ := vectorChordInfinity d simple
    let g := fun t => ![2 * p t,1,2 * q t]
    have ha (j : Fin 3) : AnalyticAt ℂ (fun t => g t j) 0 := by
      fin_cases j
      · exact analyticAt_const.mul hp
      · exact analyticAt_const
      · exact analyticAt_const.mul hq
    have he : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        g t = pivotRatios e 1 (u t) h := by
      filter_upwards [eventually_nhdsWithin_iff.mp (ev.and near)] with t ht
      by_cases h : t = 0
      · subst t
        exact ⟨h₀,by unfold g; rw [p₀,ep,eq,mul_zero]⟩
      obtain ⟨⟨hn,ex,ey⟩,hc⟩ := ht h
      obtain ⟨hm,hc⟩ := hc hn
      exact ⟨hm,by unfold g; rw [hc,ex,ey,← mul_div_assoc,← mul_div_assoc,mul_one]⟩
    refine ⟨1,fun t => g (t-x),?_,?_⟩
    · intro j
      have hj : AnalyticAt ℂ (fun t => g t j) (x-x) := by rw [sub_self]; exact ha j
      exact hj.comp (f := fun t : ℂ => t-x) (analyticAt_id.sub analyticAt_const)
    · have ht : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
        simpa using (show Tendsto (fun t : ℂ => t) (𝓝 x) (𝓝 x) from tendsto_id).sub
          (tendsto_const_nhds (x := x))
      filter_upwards [ht.eventually he] with t hh
      change ∃ h : (u (t-x)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        g (t-x) = pivotRatios e 1 (u (t-x)) h at hh
      rw [map_sub,(zeroes x).mp hz,sub_zero] at hh
      exact hh
  · obtain ⟨hx,hy⟩ := vectorChordAffine d x hz
    refine ⟨2,fun t => ![X t,Y t / 2,1],?_,?_⟩
    · intro j
      fin_cases j
      · exact hx
      · exact hy.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
      · exact analyticAt_const
    · filter_upwards [(d.ds x trivial hz).continuousAt.eventually_ne hz] with t ht
      exact ⟨mem t ht,(coords t ht).symm⟩

#print axioms markedPivotAt
end Q484.HeightFull
