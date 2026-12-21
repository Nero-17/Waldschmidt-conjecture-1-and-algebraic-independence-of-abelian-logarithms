import Q484.HeightFull.RankArchChosenGalois
import Q484.Readout.Tower
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.Readout
open Q484.AddGraph Q484.Curve Q484.Main WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem rankStopWaveFieldCast {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    [Field F] [Algebra L F] [Algebra F K] [IsScalarTower L F K] [DecidableEq K] [DecidableEq F]
    {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (identify : A.pointsOver K ≃+ Point (W.baseChange K))
    (compatK : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1])
    (φ : A.pointsOver F ≃+ Point (W.baseChange F))
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1]) (z : A.pointsOver F) :
    Point.map (W' := W) (IsScalarTower.toAlgHom L F K) (φ z) =
      identify (towerPoints L F K A.variety z) := by
  by_cases hz : z = 0
  · rw [hz,map_zero,map_zero,map_zero,map_zero]
  have hn := (map_ne_zero_iff φ φ.injective).mpr hz
  have hn' := (map_ne_zero_iff identify identify.injective).mpr
    ((map_ne_zero_iff (towerPoints L F K A.variety) (towerPoints_injective L F K A.variety)).mpr hz)
  cases hp : φ z with
  | zero => exact (hn hp).elim
  | some x y h =>
    cases hq : identify (towerPoints L F K A.variety z) with
    | zero => exact (hn' hq).elim
    | some x' y' h' =>
      obtain ⟨hm,hm'⟩ := compat z x y h hp
      obtain ⟨hnm,hnm'⟩ := compatK _ x' y' h' hq
      have co (j : Fin 3) : algebraMap F K (![x,y,1] j) = ![x',y',1] j := by
        rw [← hm',← hnm']
        exact change_eval (IsScalarTower.toAlgHom L F K) _ z.toMul hm hnm
          (e.app (U L 2) (sectionEquiv L 2 (ratio L 2 j)))
      have hx : x' = algebraMap F K x := (co 0).symm
      have hy : y' = algebraMap F K y := (co 1).symm
      subst x' y'
      rfl
#print axioms rankStopWaveFieldCast
end Q484.HeightFull
