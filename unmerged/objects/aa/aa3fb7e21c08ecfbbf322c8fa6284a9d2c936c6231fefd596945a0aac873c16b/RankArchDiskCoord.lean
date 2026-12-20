import Q484.HeightComplex.RankArchDiskBetti
import Q484.HeightFull.ChosenTowerCoordSlope
import Q484.HeightFull.ChosenTowerCoordRigid
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F] [CharZero F]
    [DecidableEq F] {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L)
    (k : Fin Ext.degree) {N : ℕ} [NeZero N]
    (E D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    (aff : A.pointsOver F ≃+ D.Point)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])

open Q484.Signed.Direct
variable [Algebra L ℂ]
include compat h1 h2 h3 h4 h6 in
theorem rankArchDiskCoord
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a d : L)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (b : D.Point → F)
    (law : JetModelSlopeLaw D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b) :
    ∀ P : killedBy N (Ext.ambientPoints F),
      chosenTowerCoord Ext e s c k P = psiManyCoord D E
        (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b
        (rankArchDiskProj Ext e D aff N P).val := by
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  have card : Nat.card (killedBy N D.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N aff).symm.trans β).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact chosenTowerCoordRigid D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6))
    (rankArchDiskProj Ext e D aff N) (chosenTowerCoord Ext e s c k) card b law
    (rankArchDiskZero Ext e s c k D aff compat he a d image)
    (rankArchDiskXY Ext e s c k E D h1 h2 h3 h4 h6 aff compat)
    (chosenTowerCoordSlope Ext e s c g₂ data σ k deg hc hs)

#print axioms rankArchDiskCoord
end
end Q484.HeightFull
