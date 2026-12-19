import Q484.CrystalFull.JetLabelPrimeTo
import Q484.CrystalFull.LiftValuation

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    {N : ℕ} (unit : IsUnit (N : B))

include he hd unit in
theorem jetLabelValuationIntegral
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (onto : Function.Surjective r)
    (T : E.toAffine.Point) (hT : N • T = 0) (ht : T ≠ 0) :
    ∃ a b : B, B.toSubring.subtype a = affineCoords E.toAffine T false ∧
      B.toSubring.subtype b = affineCoords E.toAffine T true := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  subst E D
  exact jetLabelPrimeToIntegral (R := ↥B) (K := K) W r hr onto unit T hT ht

include he hd unit in
theorem jetLabelValuation
    (cardE : Nat.card (killedBy N E.toAffine.Point) = N^2)
    (cardD : Nat.card (killedBy N D.toAffine.Point) = N^2) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point, Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
        ∀ P, (e P).val = r P.val := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨r,onto,hr⟩ := trace_valuation_reduction_of_model B W E D he.symm hd.symm
  have hn : N ≠ 0 := fun h => unit.ne_zero (by rw [h,Nat.cast_zero])
  letI : Finite (killedBy N D.toAffine.Point) :=
    Nat.finite_of_card_ne_zero (cardD.trans_ne (pow_ne_zero 2 hn))
  exact ⟨r,onto,hr,jetReductionOfIntegral (R := ↥B) B.toSubring.subtype (residue B) r hr
    (jetLabelValuationIntegral B W E D he hd unit r hr onto)
    (cardE.trans cardD.symm),fun _ => rfl⟩

end Q484.CrystalFull
