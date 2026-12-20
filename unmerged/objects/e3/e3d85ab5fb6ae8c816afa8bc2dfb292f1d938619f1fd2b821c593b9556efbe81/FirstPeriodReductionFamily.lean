import Q484.MixedSlots.FirstPeriodMarkedReduction
import Q484.MixedSlots.FirstPeriodKernelKilled
namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height IsLocalRing

theorem firstPeriodReductionFamily {I K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : I → WeierstrassCurve B) (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i) (hd : ∀ i, (W i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} 3)
    {A : I → Type} {C : Type} [∀ i, AddCommGroup (A i)] [AddCommGroup C]
    (a : ∀ i, A i ≃+ (E i).toAffine.Point) (b : ∀ i, (D i).toAffine.Point ≃+ C) :
    ∃ r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) ∧
      ∃ res : ∀ i, A i →+ C, (∀ i x, res i x = b i (r i (a i x))) ∧
      ∀ i, ∃ e : killedBy 4900 (A i) ≃+ killedBy 4900 C, ∀ x, (e x).val = res i x.val := by
  choose r hr using fun i => firstPeriodMarkedReduction B (W i) (E i) (D i)
    (he i) (hd i) countE countD (a i) (b i)
  choose s hs using fun i => (hr i).2
  exact ⟨r,fun i => (hr i).1,s,fun i => (hs i).1,fun i => (hs i).2⟩

#print axioms firstPeriodReductionFamily
end Q484.MixedSlots
