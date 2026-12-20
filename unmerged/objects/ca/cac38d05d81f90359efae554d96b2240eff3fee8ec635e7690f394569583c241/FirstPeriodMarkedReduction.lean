import Q484.MixedSlots.FirstPeriodGoodTransport

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodMarkedReduction {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} 3)
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (a : A ≃+ E.toAffine.Point) (b : D.toAffine.Point ≃+ C) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ res : A →+ C, (∀ x, res x = b (r (a x))) ∧
      ∃ e : killedBy 4900 A ≃+ killedBy 4900 C, ∀ x, (e x).val = res x.val := by
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) 3 4900]
    decide
  obtain ⟨r,_,hr,e,es⟩ := jetLabelCount B W E D he hd unit countE
    (by rw [ringChar.eq (ResidueField B) 3]; exact countD)
  exact ⟨r,hr,b.toAddMonoidHom.comp (r.comp a.toAddMonoidHom),fun _ => rfl,
    firstPeriodGoodTransport a b r ⟨e,es⟩⟩

#print axioms firstPeriodMarkedReduction
end Q484.MixedSlots
