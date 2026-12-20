import Q484.HeightComplex.RankArchDiskBetti
import Q484.HeightFull.ChosenTowerCoordRigid
import Q484.HeightFull.ChosenTowerCoordSlope
import Q484.HeightFull.RankArchTorusSectionRead
import Q484.HeightFull.HValueJetSplit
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
variable [Algebra L ℂ] [Algebra F ℂ]
include compat h1 h2 h3 h4 h6 in
theorem rankArchTorusLabelBeta
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ b₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ b₀))
    (card : Nat.card (killedBy N E.Point) = N^2)
    (b : E.Point → F)
    (law : JetModelSlopeLaw E E (AddEquiv.refl (killedBy N E.Point)) b)
    (P : killedBy N (Ext.ambientPoints F)) (hp : P ≠ 0) :
    rankArchTorusSectionBeta Ext e s c k P.val =
      b ((gridModelEquiv E D h1 h2 h3 h4 h6).symm (aff (Ext.project _ P.val))) := by
  let f := centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)
  let π := (rankArchDiskProj Ext e D aff N).trans f.symm
  let coord := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
  have hz : coord 0 = 0 := rankArchDiskZero Ext e s c k D aff compat he a₀ b₀ image
  have hxy (Q : killedBy N (Ext.ambientPoints F)) (hq : Q ≠ 0) :
      let T := (π Q).val
      let x := affineCoords E (jetLabelPoint (AddEquiv.refl (killedBy N E.Point)) T) false
      let y := affineCoords E (jetLabelPoint (AddEquiv.refl (killedBy N E.Point)) T) true
      coord Q 1 = x + E.b₂/12 ∧ coord Q 2 = 2*y+E.a₁*x+E.a₃ := by
    dsimp only
    rw [jetLabelPoint_refl (π Q).val (π Q).property]
    have h := rankArchDiskXY Ext e s c k E D h1 h2 h3 h4 h6 aff compat Q hq
    dsimp only at h
    rw [jetLabelPoint_val f _ (rankArchDiskProj Ext e D aff N Q).property] at h
    exact h
  have eq := chosenTowerCoordRigid E E _ π coord card b law hz hxy
    (chosenTowerCoordSlope Ext e s c g₂ data σ k deg hc hs) P
  have hn : (π P).val ≠ 0 := fun h =>
    hp (π.injective ((Subtype.ext h : π P = 0).trans (map_zero π).symm))
  have hb : rankArchTorusSectionBeta Ext e s c k P.val = coord P 0 := by
    unfold coord chosenTowerCoord rankArchTorusSectionBeta
    dsimp only
    split <;> rfl
  rw [hb,eq,psiManyCoord,if_neg hn]
  rfl
#print axioms rankArchTorusLabelBeta
end
end Q484.HeightFull
