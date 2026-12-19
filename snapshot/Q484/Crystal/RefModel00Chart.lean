import Q484.Crystal.ExceptionNeroSpecialN7Extend
import Q484.Crystal.TraceTransportBasis

open CategoryTheory
open scoped TensorProduct
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
universe u v
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def refModel00Pair : (K ⊗[k] (k × k)) ≃ₗ[K] (K × K) :=
  ((Module.Basis.finTwoProd k).baseChange K).equiv (Module.Basis.finTwoProd K)
    (Equiv.refl _)

theorem refModel00Pair_basis (i : Fin 2) :
    refModel00Pair k K (1 ⊗ₜ[k] (Module.Basis.finTwoProd k i)) =
      Module.Basis.finTwoProd K i := by
  rw [← Module.Basis.baseChange_apply]
  rw [refModel00Pair, Module.Basis.equiv_apply]
  rfl

variable {k K} {M : Type u} [Category.{v} M]
    (dr : Mᵒᵖ ⥤ ModuleCat.{0} k) (S₀ : M)
    (a : dr.obj (Opposite.op S₀) ≃ₗ[k] (k × k))
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]

def refModel00Chart :
    (dr ⋙ specialN7Extend k K).obj (Opposite.op S₀) ≃ₗ[K]
      (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology :=
  ((LinearEquiv.baseChange k K _ _ a).trans (refModel00Pair k K)).trans (traceTransportBasis W).equiv

theorem refModel00Chart_basis (i : Fin 2) :
    refModel00Chart dr S₀ a W (1 ⊗ₜ[k] a.symm (Module.Basis.finTwoProd k i)) =
      (traceTransportBasis W).equiv (Module.Basis.finTwoProd K i) := by
  change (traceTransportBasis W).equiv (refModel00Pair k K
    (a.toLinearMap.baseChange K (1 ⊗ₜ[k] a.symm (Module.Basis.finTwoProd k i)))) = _
  rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    refModel00Pair_basis]

theorem refModel00Chart_columns :
    refModel00Chart dr S₀ a W (1 ⊗ₜ[k] a.symm (1,0)) =
      (traceTransportBasis W).equiv (1,0) ∧
    refModel00Chart dr S₀ a W (1 ⊗ₜ[k] a.symm (0,1)) =
      (traceTransportBasis W).equiv (0,1) := by
  constructor
  · simpa using refModel00Chart_basis dr S₀ a W 0
  · simpa using refModel00Chart_basis dr S₀ a W 1

#print axioms refModel00Chart_columns
end
end Q484.Crystal.NeroFirstCopy
