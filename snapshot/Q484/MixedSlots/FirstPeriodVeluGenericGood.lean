import Q484.MixedSlots.FirstPeriodKernelNative

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve IsLocalRing

theorem firstPeriodVeluGenericGood {K : Type*} [Field K]
    (B : ValuationSubring K) (W : WeierstrassCurve B)
    (T : WeierstrassCurve (ResidueField B)) [hT : T.IsElliptic]
    (h : W.map (residue B) = T) :
    W.IsElliptic ∧ (W.map B.toSubring.subtype).IsElliptic := by
  have unitT : IsUnit T.Δ := by
    cases hT with
    | mk hu => exact hu
  have unitW : IsUnit W.Δ := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hn := unitT.ne_zero
    rw [← h, WeierstrassCurve.map_Δ] at hn
    exact hn
  refine ⟨⟨unitW⟩, ⟨?_⟩⟩
  rw [WeierstrassCurve.map_Δ]
  exact unitW.map B.toSubring.subtype

#print axioms firstPeriodVeluGenericGood
end Q484.Crystal.NeroFirstCopy
