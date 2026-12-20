import Q484.HeightFull.MarkedPivotAt
import Q484.HeightFull.MarkedAffineStandard
import Q484.HeightFull.MarkedAffineAt
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000

theorem markedUniformContinuous {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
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
    : Continuous (fun z => (u z).toMul.left (⊥ : PrimeSpectrum ℂ)) := by
  apply continuous_def.mpr
  intro W hw
  let V : A.variety.left.Opens := ⟨W,hw⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨y,_,hy⟩ := markedAffineAt u (fun z => markedAffineStandard e he u z
    (markedPivotAt e u d simple zeroes mem coords h₀ p₀ near z)) x V hx
  filter_upwards [hy] with z hz
  change (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V
  rw [← hz]
  exact (show V.toScheme from (y z).left (⊥ : PrimeSpectrum ℂ)).property
#print axioms markedUniformContinuous
end Q484.HeightFull
