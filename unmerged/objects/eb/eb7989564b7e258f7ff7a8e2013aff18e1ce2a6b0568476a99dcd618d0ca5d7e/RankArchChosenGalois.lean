import Q484.HeightComplex.RankArchAff
import Q484.Height.WeierstrassKernel
import Q484.Geometry.Galois
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra weierstrassKernelAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [DecidableEq K]
    {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (identify : A.pointsOver K ≃+ Point (W.baseChange K))
    (compatK : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1])
include compatK in
theorem rankArchChosenGalois (g : K ≃ₐ[L] K) (z : A.pointsOver K) :
    identify (g • z) = Point.map (W' := W) g.toAlgHom (identify z) := by
  by_cases hz : z = 0
  · rw [hz,smul_zero,map_zero,map_zero]
  have hn := (map_ne_zero_iff identify identify.injective).mpr hz
  have hn' := (map_ne_zero_iff identify identify.injective).mpr ((map_ne_zero_iff (DistribMulAction.toAddEquiv (A.pointsOver K) g)
    (DistribMulAction.toAddEquiv (A.pointsOver K) g).injective).mpr hz)
  cases hp : identify z with
  | zero => exact (hn hp).elim
  | some x y h =>
    cases hq : identify (g • z) with
    | zero => exact (hn' hq).elim
    | some x' y' h' =>
      obtain ⟨hm,hm'⟩ := compatK z x y h hp
      obtain ⟨hnm,hnm'⟩ := compatK (g • z) x' y' h' hq
      have co (j : Fin 3) : g (![x,y,1] j) = ![x',y',1] j := by
        rw [← hm',← hnm']
        exact change_eval g.toAlgHom _ z.toMul hm hnm
          (e.app (U L 2) (sectionEquiv L 2 (ratio L 2 j)))
      have hx : x' = g x := (co 0).symm
      have hy : y' = g y := (co 1).symm
      subst x' y'
      rfl
include compatK in
theorem rankArchChosenKernel (l : Nat.Primes) (g : weierstrassKernel W K l.val)
    (z : A.pointsOver K) : identify (g • z) = g • identify z :=
  rankArchChosenGalois e W identify compatK g.val z
#print axioms rankArchChosenGalois
#print axioms rankArchChosenKernel
end Q484.HeightFull
