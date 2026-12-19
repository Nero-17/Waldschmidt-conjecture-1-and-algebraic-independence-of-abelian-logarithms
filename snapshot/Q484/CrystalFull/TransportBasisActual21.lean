import Q484.Crystal.TraceTransportMatrixAction
import Q484.Crystal.TraceTransportBasisScalar

namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 4000000

theorem transportBasisActual21 {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ} {A W : WeierstrassCurve.Affine R}
    [A.IsElliptic] [W.IsElliptic] (P : TraceFrobAction g N A W q) (v : R × R) :
    ∀ i j, Submodule.Quotient.mk (p := cechBoundaries
      (kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)) _
      (kahlerTotalSquare R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)))
      (P.cover.cycles i j ((traceTransportBasis W).vector v)) =
        Submodule.Quotient.mk ((traceTransportBasis A).vector (P.coords v)) ∧
      ∃ b, P.cover.oneMap i j ((traceTransportBasis W).vector v).val -
        ((traceTransportBasis A).vector (P.coords v)).val =
          kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) b := by
  intro i j
  have act : P.cover.homologyMap i j ((traceTransportBasis W).equiv v) =
      (traceTransportBasis A).equiv (P.coords v) := by
    rw [P.cover.homology_independent P.start P.stop i j]
    exact ((traceTransportBasis A).equiv.apply_symm_apply _).symm
  have h := congrArg (curveCechForms R A.CoordinateRing (pdInfinityRing A)
    (pdAffineIntersection A)) act
  simp only [PrimitiveCover.homologyMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,trace_basis_forms_equiv] at h
  change Submodule.Quotient.mk (p := cechBoundaries
    (kahlerTotalD R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)) _
    (kahlerTotalSquare R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)))
    (P.cover.cycles i j ((traceTransportBasis W).vector v)) =
      Submodule.Quotient.mk ((traceTransportBasis A).vector (P.coords v)) at h
  refine ⟨h,?_⟩
  rw [Submodule.Quotient.eq] at h
  obtain ⟨b,hb⟩ := h
  exact ⟨b,congrArg Subtype.val hb.symm⟩

#print axioms transportBasisActual21
end Q484.CrystalFull
