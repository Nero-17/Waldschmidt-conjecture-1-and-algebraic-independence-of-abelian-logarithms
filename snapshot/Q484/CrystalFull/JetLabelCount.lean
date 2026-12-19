import Q484.CrystalFull.JetLabelValuation
import Q484.Crystal.TraceCount

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

theorem jetLabelCount {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    {N : ℕ} (unit : IsUnit (N : B))
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B))) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point, Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
        ∀ P, (e P).val = r P.val := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  have hn : 0 < N := Nat.pos_of_ne_zero (fun h => unit.ne_zero (by rw [h,Nat.cast_zero]))
  apply jetLabelValuation B W E D he hd unit
  · apply countE K E N hn
    exact mt (CharP.cast_eq_zero_iff K (ringChar K) N).mpr
      (by simpa using (unit.map B.toSubring.subtype).ne_zero)
  · apply countD (ResidueField B) D N hn
    exact mt (CharP.cast_eq_zero_iff (ResidueField B) (ringChar (ResidueField B)) N).mpr
      (by simpa using (unit.map (residue B)).ne_zero)

end Q484.CrystalFull
