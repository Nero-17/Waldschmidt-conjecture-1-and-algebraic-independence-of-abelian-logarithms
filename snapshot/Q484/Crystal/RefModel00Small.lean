import Q484.Crystal.RefModel00Chart
open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (D : WeierstrassCurve.Affine k) [D.IsElliptic]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]

def refModel00HOne : ModuleCat.{0} k :=
  ModuleCat.of k (curveCech k D.CoordinateRing (pdInfinityRing D) (pdAffineIntersection D)).homology

def refModel00Small :
    (specialN7Extend k K).obj (refModel00HOne D) ≃ₗ[K]
      (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology :=
  ((LinearEquiv.baseChange k K _ _ (traceTransportBasis D).equiv.symm).trans
    (refModel00Pair k K)).trans (traceTransportBasis W).equiv

theorem refModel00SmallBasis (i : Fin 2) :
    refModel00Small D W (1 ⊗ₜ[k] (traceTransportBasis D).equiv (Module.Basis.finTwoProd k i)) =
      (traceTransportBasis W).equiv (Module.Basis.finTwoProd K i) := by
  change (traceTransportBasis W).equiv (refModel00Pair k K
    ((traceTransportBasis D).equiv.symm.toLinearMap.baseChange K
      (1 ⊗ₜ[k] (traceTransportBasis D).equiv (Module.Basis.finTwoProd k i)))) = _
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    refModel00Pair_basis]

theorem refModel00SmallColumns (h : D.map (algebraMap k K) = W) :
    D.map (algebraMap k K) = W ∧
    refModel00Small D W (1 ⊗ₜ[k] (traceTransportBasis D).equiv (1,0)) =
      (traceTransportBasis W).equiv (1,0) ∧
    refModel00Small D W (1 ⊗ₜ[k] (traceTransportBasis D).equiv (0,1)) =
      (traceTransportBasis W).equiv (0,1) := by
  refine ⟨h,?_,?_⟩
  · simpa using refModel00SmallBasis D W 0
  · simpa using refModel00SmallBasis D W 1

#print axioms refModel00SmallColumns
end
end Q484.Crystal.NeroFirstCopy
