import Q484.HeightFull.RankArchVectorAdd
import Q484.HeightFull.RankArchTorusSectionRead
import Q484.HeightFull.VectorPairScale
import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchInclInj
import Q484.HeightFull.MarkedArchSigma
import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L}

attribute [local instance] sectionAlgebra
theorem chosenTowerVectorAdd (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (model : MarkedArchClassical E e s c g₂)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G : Type} [AddCommGroup G] (v : G →+ E.ambientPoints F) (π : G →+ A.pointsOver F)
    (proj : ∀ x, E.project _ (v x) = π x)
    {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (σ : F →+* K) (M : WeierstrassCurve K) [M.IsElliptic]
    (P : A.pointsOver F →+ M.toAffine.Point)
    (hg₂ : σ (algebraMap L F g₂) = M.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (markedX (aff u)) = affineCoords M.toAffine (P u) false + M.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (markedY (aff u)) = 2*affineCoords M.toAffine (P u) true +
      M.a₁*affineCoords M.toAffine (P u) false + M.a₃) :
    let β := fun a => rankArchTorusSectionBeta E e s c k (v a)
    ∀ a b, P (π a) ≠ 0 → P (π b) ≠ 0 → P (π a) + P (π b) ≠ 0 →
      σ (β (a+b)) = σ (β a) + σ (β b) -
        (Q484.HeightDisk.longAffineSlope M (P (π a)) (P (π b)) + M.a₁/2) := by
  intro β
  choose lg law using fun b : A.pointsOver F =>
    model.onto (restrictPoints A.variety (changeArrow τ) b)
  have xy := markedArchAffineXY e g₂ g₃ aff inj compat τ model.projC model.X model.Y model.chart
  let d : MarkedArchSigmaData τ.toRingHom (algebraMap L F g₂)
      (fun b => markedX (aff b)) (fun b => markedY (aff b)) model.S lg := {
    C := A.pointsOver ℂ
    A := model.U₀
    X := model.X
    Y := model.Y
    ζ := model.ζ
    disc := model.disc
    emb := restrictPoints A.variety (changeArrow τ)
    proj := model.projC
    Λ := model.Λ
    quasi := model.quasi
    periods := model.h
    exactness := model.exactness
    law := law
    nz := by
      intro a z he ha hz
      exact ((map_ne_zero_iff _ (markedArchInclInj A τ)).mpr ha)
        (he.symm.trans ((model.hz z).mp hz))
    hp := fun a z he ha => (xy a z he ha).1
    hy := fun a z he ha => (xy a z he ha).2
    ode := by
      intro z hz
      rw [show τ.toRingHom (algebraMap L F g₂) = algebraMap L ℂ g₂ from τ.commutes g₂]
      exact model.ode z hz }
  have hinj := (vectorPairScale E (algebraMap L ℂ) (fun _ => c) deg
    (fun he => hc (congrFun he k))).1
  have read := rankArchTorusSectionRead E e s c g₂ model k τ deg hc hs v π
    (AddEquiv.refl (A.pointsOver F)) proj
  exact rankArchVectorAdd d π β model.expV _ hinj (vectorLocalAtZero E e s)
    ((restrictPoints E.total (changeArrow τ)).comp v) model.ch read σ M P hg₂ hx hy
#print axioms chosenTowerVectorAdd
end Q484.HeightFull
