import Q484.HeightFull.VectorCommonUniform
import Q484.HeightFull.VectorPlaneEquation
import Q484.HeightFull.VectorPlaneEvaluate
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)

attribute [local instance] MvPolynomial.weightedGradedAlgebra
open Q484.Height Q484.Height.MarkedProjection
theorem vectorPlaneDescent (univ : E.universal) (deg : E.degree = 1)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    [Algebra K ℂ] (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (ker : ∀ z ∈ L.lattice, l z = 0) {X Y : ℂ → ℂ}
    (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (a₄ a₆ : K)
    (curve : ∀ z ∉ L.lattice, (Y z/2)^2 = X z^3 + algebraMap K ℂ a₄ * X z + algebraMap K ℂ a₆) :
  obtain ⟨h₀,p₀,_⟩ := vectorPlaneCoordinates e l X Y L hx hz mem coords
  obtain ⟨cover,hinv⟩ := vectorPlaneCover e l surj L ker h₀ evenX oddY
    (fun z hm => ⟨mem z hm,coords z hm⟩)
  have eqw := vectorPlaneEquation e he a₄ a₆
    (vectorPlaneEvaluate e l surj L.lattice ker h₀ p₀ X Y mem coords a₄ a₆ curve)
  exact vectorCommonUniform E e univ deg he cover hinv a₄ a₆ eqw
#print axioms vectorPlaneDescent
end Q484.HeightFull
