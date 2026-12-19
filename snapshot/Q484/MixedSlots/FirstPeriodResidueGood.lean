import Q484.CrystalFull.JetLabelCount
import Q484.Crystal.TraceResidueMap

namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodResidueGood {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} 3)
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r) :
    ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val := by
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) 3 4900]
    decide
  obtain ⟨s,_,hs,e,es⟩ := jetLabelCount B W E D he hd unit countE
    (by rw [ringChar.eq (ResidueField B) 3]; exact countD)
  have h := TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) hs hr
  exact ⟨e,fun x => (es x).trans (congrFun h x.val)⟩

#print axioms firstPeriodResidueGood
end Q484.Crystal
