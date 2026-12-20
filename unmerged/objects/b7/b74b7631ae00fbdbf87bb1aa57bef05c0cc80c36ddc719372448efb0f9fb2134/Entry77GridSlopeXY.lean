import Q484.Katz.Entry77GridAffine
import Q484.HeightFull.ChosenTowerCoordSlope
namespace Q484.Katz
open Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (τ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)

variable {K R : Type} [Field K] [DecidableEq K] [CharZero K] [Field R] [DecidableEq R]

theorem entry77GridSlopeXY (σ : F →+* K) (W : WeierstrassCurve K)
    (D : WeierstrassCurve.Affine K) [W.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -W.c₄/48) (h6 : D.a₆ = -W.c₆/864)
    (P : killedBy N (E.ambientPoints F)) (T : W.toAffine.Point)
    (matched : ∃ x y : F,
      (∃ hy : (E.project _ P.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (E.project _ P.val) hy = ![x,y,1]) ∧
      (∃ h, gridModelEquiv W.toAffine D h1 h2 h3 h4 h6 T = .some (σ x) (σ y) h)) :
    σ (chosenTowerCoord E e s c k P 1) = affineCoords W.toAffine T false + W.b₂/12 ∧
    σ (chosenTowerCoord E e s c k P 2) = 2*affineCoords W.toAffine T true +
      W.a₁*affineCoords W.toAffine T false + W.a₃ := by
  obtain ⟨x,y,⟨hm,hm'⟩,hk⟩ := matched
  unfold chosenTowerCoord
  dsimp only
  rw [dite_eq_left hm,hm']
  exact entry77GridLong σ W D h1 h2 h3 h4 h6 T x y hk
#print axioms entry77GridSlopeXY
end
end Q484.Katz

