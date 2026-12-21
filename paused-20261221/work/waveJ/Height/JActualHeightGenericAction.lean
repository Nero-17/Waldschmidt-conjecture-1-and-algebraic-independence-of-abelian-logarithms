import JActualHeightPDBaseChange
import Q484.CrystalFull.TransportGraphMatrix
namespace Q484.Crystal
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5500000

theorem actualPDGenericAction (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (G : Module.End R (curveCech R H.CoordinateRing (pdInfinityRing H)
      (pdAffineIntersection H)).homology)
    (comm : ∀ n : ℕ,
      let S := R ⧸ J^(n+1)
      let A := H.map (Ideal.Quotient.mk (J^(n+1)))
      ∃ N : ℕ, ∃ P : TraceFrobAction (traceTransportPadicPD p S) N A A (p^1),
        ∀ x, (traceCurveExtension H S).map (G x) =
          P.cover.homologyMap P.start P.stop ((traceCurveExtension H S).map x))
    {K : Type} [Field K] [CharZero K] [Algebra R K]
    (G' : Module.End K (transportH1 (H.map (algebraMap R K))))
    (generic : ∀ x, (traceCurveExtension H K).map (G x) =
      G' ((traceCurveExtension H K).map x)) :
    transportCohomMatrix (H.map (algebraMap R K)) (H.map (algebraMap R K)) G' =
      (c.matrix hv).map (algebraMap R K) := by
  let e := (traceTransportBasis H).equiv
  let e' := (traceTransportBasis (H.map (algebraMap R K))).equiv
  let L := e.symm.toLinearMap.comp (G.comp e.toLinearMap)
  let L' := e'.symm.toLinearMap.comp (G'.comp e'.toLinearMap)
  have eq : traceTransportRowMatrix L = c.matrix hv := actualPDBaseChange H hv c G comm
  rw [← eq]
  symm
  refine traceTransportRowMatrix_map (algebraMap R K) L L' ?_
  intro x
  apply e'.injective
  change e' (e'.symm (G' (e' (algebraMap R K x.1, algebraMap R K x.2)))) =
    e' (algebraMap R K (L x).1, algebraMap R K (L x).2)
  rw [LinearEquiv.apply_symm_apply]
  have scalar (y : R × R) : (traceCurveExtension H K).map (e y) =
      e' (algebraMap R K y.1, algebraMap R K y.2) := trace_transport_basis_scalar H K y
  rw [← scalar x, ← scalar (L x), ← generic]
  have h : e (L x) = G (e x) := e.apply_symm_apply _
  rw [h]
end Q484.Crystal

