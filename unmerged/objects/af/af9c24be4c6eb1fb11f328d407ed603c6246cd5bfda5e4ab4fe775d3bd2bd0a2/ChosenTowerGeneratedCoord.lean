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
variable [Algebra L ℂ]
include compat h1 h2 h3 h4 h6 in
theorem chosenTowerGeneratedCoord
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ b₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ b₀))
    (coords : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (b : E.Point → F)
    (law : JetModelSlopeLaw E E (AddEquiv.refl (killedBy N E.Point)) b)
    : ∀ a, chosenTowerCoord Ext e s c k ((chosenTowerLabel Ext e coords).symm a).val =
      (psiManyCoord E E (AddEquiv.refl (killedBy N E.Point)) b ∘
        (aff.trans (gridModelEquiv E D h1 h2 h3 h4 h6).symm)) (coords.symm a).val := by
  intro a
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  let P := ((chosenTowerLabel Ext e coords).symm a).val
  have card : Nat.card (killedBy N E.Point) = N^2 := by
    rw [Nat.card_congr (centerRestrict N (aff.trans (gridModelEquiv E D h1 h2 h3 h4 h6).symm)).symm.toEquiv,
      Nat.card_congr coords.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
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
  refine eq.trans ?_
  exact congrArg (psiManyCoord E E (AddEquiv.refl (killedBy N E.Point)) b)
    (congrArg (gridModelEquiv E D h1 h2 h3 h4 h6).symm (rankArchDiskBetti Ext e D aff coords a))
#print axioms chosenTowerGeneratedCoord
end
end Q484.HeightFull
