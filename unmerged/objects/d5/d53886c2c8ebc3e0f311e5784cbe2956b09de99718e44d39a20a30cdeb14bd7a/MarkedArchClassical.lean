import Q484.HeightComplex.VectorOrbitProject
import Q484.HeightFull.MarkedOrbitFiniteBasis
import Q484.HeightFull.MarkedArchOrbitScale
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData

open Filter Topology
structure MarkedArchClassical (c g₂ : L) where
  projC : ℂ →+ A.pointsOver ℂ
  Λ : ℤ × ℤ →+ ℂ
  quasi : ℤ × ℤ →+ ℂ
  periods : FW.Periods
  eq : ∀ k, Λ k = FW.period periods k
  onto : Function.Surjective projC
  exactness : ∀ w, projC w = 0 ↔ ∃ a, Λ a = w
  S : ℂ → ℂ
  U₀ : ℂ → ℂ
  X : ℂ → ℂ
  Y : ℂ → ℂ
  ζ : ℂ → ℂ
  disc : SlopeDisc S U₀ X Y ζ ⊤
  h : SigmaPeriods S Λ quasi
  hU : Continuous U₀
  hz : ∀ z, S z = 0 ↔ projC z = 0
  ode : ∀ v, S v ≠ 0 → deriv Y v = 6 * X v ^ 2 - algebraMap L ℂ g₂ / 2
  chart : ∀ z, projC z ≠ 0 → ∃ hy : (projC z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
    pivotRatios e 2 (projC z) hy = ![X z,Y z/2,1]
  expV : ℂ × ℂ →+ E.ambientPoints ℂ
  lift : Function.Surjective expV
  ch : ∀ a b, projC a ≠ 0 → expV (a,b + ζ a) =
    vectorLocalAtZero E e s (projC a) + vectorPairMap E (algebraMap L ℂ) (fun _ => c) b
  vertical : ∀ a, expV (0,a) = 0 → a = 0
  periodV : ∀ k, expV (Λ k,quasi k) = 0
  proj : ∀ a b, expV (a,b) = 0 → projC a = 0

#check MarkedArchClassical
end Q484.HeightFull

