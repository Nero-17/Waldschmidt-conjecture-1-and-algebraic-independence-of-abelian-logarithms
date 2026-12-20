import Q484.MixedSlots.FirstPeriodResidueGood

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

variable {I K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : I → WeierstrassCurve B) (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i) (hd : ∀ i, (W i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} 3)

include he hd countE countD

theorem firstPeriodIntegralFamily :
    ∃ r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, Function.Surjective (r i)) ∧
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) ∧
      ∀ i, ∃ e : killedBy 4900 (E i).toAffine.Point ≃+ killedBy 4900 (D i).toAffine.Point,
        ∀ x, (e x).val = r i x.val := by
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) 3 4900]
    decide
  choose r hr using fun i => jetLabelCount B (W i) (E i) (D i) (he i) (hd i) unit countE
    (by rw [ringChar.eq (ResidueField B) 3]; exact countD)
  exact ⟨r, fun i => (hr i).1, fun i => (hr i).2.1, fun i => (hr i).2.2⟩

theorem firstPeriodIntegralFamilyOfResidue
    (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
    (hr : ∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) :
    (∀ i, Function.Surjective (r i)) ∧
    ∀ i, ∃ e : killedBy 4900 (E i).toAffine.Point ≃+ killedBy 4900 (D i).toAffine.Point,
      ∀ x, (e x).val = r i x.val := by
  obtain ⟨s, surj, hs, good⟩ := firstPeriodIntegralFamily B W E D he hd countE countD
  have eq : r = s := by
    funext i
    apply AddMonoidHom.ext
    exact congrFun (TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) (hr i) (hs i))
  rw [eq]
  exact ⟨surj, good⟩

#print axioms firstPeriodIntegralFamily
#print axioms firstPeriodIntegralFamilyOfResidue
end Q484.MixedSlots

