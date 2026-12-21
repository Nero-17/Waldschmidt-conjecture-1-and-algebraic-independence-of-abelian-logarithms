import JActualHeightPDScalarRows
namespace Q484.Crystal
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
set_option maxHeartbeats 5500000

theorem actualPDBaseChange (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (G : Module.End R (curveCech R H.CoordinateRing (pdInfinityRing H)
      (pdAffineIntersection H)).homology)
    (comm : ∀ n : ℕ,
      let S := R ⧸ J^(n+1)
      let A := H.map (Ideal.Quotient.mk (J^(n+1)))
      ∃ N : ℕ, ∃ P : TraceFrobAction (traceTransportPadicPD p S) N A A (p^1),
        ∀ x, (traceCurveExtension H S).map (G x) =
          P.cover.homologyMap P.start P.stop ((traceCurveExtension H S).map x)) :
    let e := (traceTransportBasis H).equiv
    traceTransportRowMatrix (e.symm.toLinearMap.comp (G.comp e.toLinearMap)) =
      c.matrix hv := by
  intro e
  let L := e.symm.toLinearMap.comp (G.comp e.toLinearMap)
  apply actualPDScalarRows H hv c
  intro n S A
  obtain ⟨N,P,h⟩ := comm n
  refine ⟨N,P,?_⟩
  intro i
  let b : R × R := if i = 0 then (1,0) else (0,1)
  have row : (traceTransportRowMatrix L i 0, traceTransportRowMatrix L i 1) = L b := by
    fin_cases i <;> simp [traceTransportRowMatrix,b]
  have image : e (traceTransportRowMatrix L i 0, traceTransportRowMatrix L i 1) = G (e b) := by
    rw [row]
    exact e.apply_symm_apply _
  change (traceCurveExtension H S).map
    (e (traceTransportRowMatrix L i 0, traceTransportRowMatrix L i 1)) = _
  rw [image,h]
  have base := trace_transport_basis_scalar H S b
  change (traceCurveExtension H S).map (e b) = _ at base
  rw [base]
  fin_cases i <;> simp [b] <;> rfl
end Q484.Crystal

