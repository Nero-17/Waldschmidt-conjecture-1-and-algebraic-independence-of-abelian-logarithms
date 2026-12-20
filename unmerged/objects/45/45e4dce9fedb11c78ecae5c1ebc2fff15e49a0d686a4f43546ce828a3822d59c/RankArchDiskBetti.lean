import Q484.HeightFull.ChosenTowerLabel
import Q484.HeightFull.GridModelEquiv
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.HeightFull.RankMilneAffineOutside
import Q484.CrystalFull.JetLabelLift
import Q484.Crystal.AffineChart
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

def rankArchDiskProj (N : ℕ) [NeZero N] :
    killedBy N (Ext.ambientPoints F) ≃+ killedBy N D.Point :=
  (AddEquiv.ofBijective (torsionProjection N (Ext.project (Over.mk (fieldSpecMap L F))))
    (markedTorsionBijective Ext e F N (NeZero.pos N))).trans (centerRestrict N aff)

theorem rankArchDiskBetti [Algebra L ℂ] (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (v : ZMod N × ZMod N) :
    (rankArchDiskProj Ext e D aff N ((chosenTowerLabel Ext e β).symm v).val).val =
      aff (β.symm v).val :=
  congrArg aff (chosenTowerLabel_spec Ext e β v)

include compat in
theorem rankArchDiskZero [Algebra F ℂ]
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a b : L)
    (image : Set.range e = ↑(vectorCubicSet a b)) :
    chosenTowerCoord Ext e s c k (0 : killedBy N (Ext.ambientPoints F)) = 0 := by
  have hz := rankMilneAffineOutside e he a b image D aff compat
  unfold chosenTowerCoord
  dsimp only
  rw [dite_eq_right]
  change (Ext.project _ (0 : Ext.ambientPoints F)).toMul.left (⊥ : PrimeSpectrum F) ∉ _
  rw [map_zero]
  exact hz

include compat h1 h2 h3 h4 h6 in
theorem rankArchDiskXY (P : killedBy N (Ext.ambientPoints F)) (hp : P ≠ 0) :
    let T := (rankArchDiskProj Ext e D aff N P).val
    let f := centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)
    let x := affineCoords E (jetLabelPoint f T) false
    let y := affineCoords E (jetLabelPoint f T) true
    chosenTowerCoord Ext e s c k P 1 = x + E.b₂/12 ∧
    chosenTowerCoord Ext e s c k P 2 = 2*y+E.a₁*x+E.a₃ := by
  intro T f x y
  have hn : T ≠ 0 := fun h =>
    (map_ne_zero_iff _ (rankArchDiskProj Ext e D aff N).injective).mpr hp (Subtype.ext h)
  have hT : N • T = 0 := (rankArchDiskProj Ext e D aff N P).property
  have hv : jetLabelPoint f T = (gridModelEquiv E D h1 h2 h3 h4 h6).symm T :=
    jetLabelPoint_val f T hT
  change chosenTowerCoord Ext e s c k P 1 = affineCoords E (jetLabelPoint f T) false + E.b₂/12 ∧
    chosenTowerCoord Ext e s c k P 2 = 2*affineCoords E (jetLabelPoint f T) true +
      E.a₁*affineCoords E (jetLabelPoint f T) false+E.a₃
  rw [hv]
  cases ht : T with
  | zero => exact (hn ht).elim
  | some u v h =>
    obtain ⟨hm,hm'⟩ := compat (Ext.project _ P.val) u v h ht
    unfold chosenTowerCoord
    dsimp only
    rw [dite_eq_left hm,hm']
    change u = (u-E.b₂/12)+E.b₂/12 ∧
      2*v = 2*(v-(E.a₁*(u-E.b₂/12)+E.a₃)/2)+E.a₁*(u-E.b₂/12)+E.a₃
    constructor <;> ring

#print axioms rankArchDiskBetti
#print axioms rankArchDiskZero
#print axioms rankArchDiskXY
end
end Q484.HeightFull
