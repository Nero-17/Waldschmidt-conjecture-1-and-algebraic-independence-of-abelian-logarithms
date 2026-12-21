import JActualHeightFrobReduction
import Q484.CrystalFull.TransportLiftSquare
namespace Q484.Crystal
set_option maxHeartbeats 5000000
section
variable {R : Type} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]

theorem actualPDHomologyRows (P : TraceFrobAction g N A W q)
    (l : TraceFrobU I A W q) (t : TraceFrobV I A W q) (i : Fin 2) :
    P.cover.homologyMap l t ((traceTransportBasis W).equiv
      (if i = 0 then (1,0) else (0,1))) =
      (traceTransportBasis A).equiv (P.matrix i 0, P.matrix i 1) := by
  rw [← P.cover.homology_independent l t P.start P.stop]
  apply (traceTransportBasis A).equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change P.coords (if i = 0 then (1,0) else (0,1)) =
    (P.matrix i 0, P.matrix i 1)
  fin_cases i <;> simp [TraceFrobAction.matrix, traceTransportRowMatrix]
end

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}

theorem actualCompletePDRows (H : WeierstrassCurve.Affine R) [H.IsElliptic]
    (hv : ¬ IsUnit (p:R)) (c : TraceFrobRelated p 1 H H)
    (n N : ℕ) :
    let f := Ideal.Quotient.mk (J^(n+1))
    let A := H.map f
    ∀ (P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) N A A (p^1))
      (i : Fin 2),
      P.cover.homologyMap P.start P.stop ((traceTransportBasis A).equiv
        (if i = 0 then (1,0) else (0,1))) =
        (traceTransportBasis A).equiv (f (c.matrix hv i 0), f (c.matrix hv i 1)) := by
  intro f A P i
  have h := actualPDHomologyRows P P.start P.stop i
  have eq := trace_complete_frob_reduce H H hv 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 n N P
  rw [← eq] at h
  exact h
end Q484.Crystal

