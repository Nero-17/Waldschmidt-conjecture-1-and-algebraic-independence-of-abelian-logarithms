import Q484.MixedSlots.FirstPeriodIntegralFamily
import Q484.MixedSlots.FirstPeriodSpecialDescent
import Q484.MixedSlots.FirstPeriodSpecialInfinite

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodIntegralSpecialFamily {I K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : I → WeierstrassCurve B) (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i) (hd : ∀ i, (W i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K)) (countD : TraceTorsionCount.{0} 3)
    (H : ∀ l : I × Fin 4, AddSubgroup (E l.1).toAffine.Point) [∀ l, Fintype (H l)]
    (bound : ∀ l, H l ≤ killedBy 4900 (E l.1).toAffine.Point) :
    ∃ r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, Function.Surjective (r i)) ∧
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) ∧
      (∀ i, ∃ e : killedBy 4900 (E i).toAffine.Point ≃+ killedBy 4900 (D i).toAffine.Point,
        ∀ x, (e x).val = r i x.val) ∧
      ∀ l, (∀ h : H l, h ≠ 0 → r l.1 h.val ≠ 0) ∧ ∃ y, y ∉ (H l).map (r l.1) := by
  obtain ⟨r,surj,hr,good⟩ := firstPeriodIntegralFamily B W E D he hd countE countD
  refine ⟨r,surj,hr,good,?_⟩
  intro l
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  letI : Infinite (D l.1).toAffine.Point := firstPeriodSpecialInfinite countD (D l.1)
  exact firstPeriodSpecialInputs (r l.1) (H l) (bound l) (good l.1)

#print axioms firstPeriodIntegralSpecialFamily
end Q484.MixedSlots
