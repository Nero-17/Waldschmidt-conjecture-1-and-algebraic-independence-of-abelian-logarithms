import Q484.MixedSlots.FirstPeriodLocalOrder
import Q484.MixedSlots.FirstPeriodKernelResidue
import Q484.MixedSlots.FirstPeriodPointNative
import Q484.Crystal.ExceptionEtale
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing NeroFirstCopy

open Q484.MixedSlots
theorem firstPeriodKernelNative {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    [IsSepClosed (ResidueField B)]
    (ζ J : D.toAffine.Point →+ D.toAffine.Point)
    (cycl : ∀ x, ζ (ζ x) + ζ x + x = 0)
    (twist : ∀ x, J (ζ x) = ζ (ζ (J x)))
    (jj : ∀ x, J (J x) = -x)
    :
    let φ := firstPeriodPointMaps J (firstPeriodPointW ζ)
    (∀ j, Nat.card (φ j).ker = firstDenominator j ^ 2) ∧
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
        (∀ P, (e P).val = r P.val) ∧
        ∀ j, ∃ L : AddSubgroup E.toAffine.Point, Nat.card L = firstDenominator j ^ 2 ∧
          (∀ x, x ∈ L ↔ 4900 • x = 0 ∧ φ j (r x) = 0) ∧
          ∃ f : L ≃+ (φ j).ker, ∀ x, (f x).val = r x.val := by
  have cp : ringChar (ResidueField B) = 3 := ringChar.eq (ResidueField B) 3
  have count : TraceTorsionCount.{0} 3 := cp ▸ countD
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (count _ D 25 (by decide) (by decide))
    (count _ D 196 (by decide) (by decide))
    (count _ D (25^2) (by decide) (by decide))
    (count _ D (196^2) (by decide) (by decide))
  exact ⟨order,firstPeriodKernelResidue B W E D he hd countE countD
    (firstPeriodPointMaps J (firstPeriodPointW ζ)) order⟩
#print axioms firstPeriodKernelNative
end Q484.Crystal
