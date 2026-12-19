import Q484.Crystal.TraceChangeResidue
import Q484.Crystal.TraceRatBetween
import Q484.Crystal.TraceEndRing

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

set_option maxHeartbeats 1200000 in
theorem deuring72_quotient_action {L k : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [Field k] [DecidableEq k]
    (C : ValuationSubring L) (t : C →+* k)
    (F V : WeierstrassCurve L) [F.IsElliptic] [V.IsElliptic]
    (Y : WeierstrassCurve k) [Y.IsElliptic]
    (u : F.toAffine.Point →+ Y.toAffine.Point) (r : V.toAffine.Point → Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (rv : TracePointResidue (B := ↥C) C.toSubring.subtype t V Y r)
    (α : AddMonoid.End Y.toAffine.Point) (m : ℤ)
    (q : F.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (compat : ∀ x, r (q x) = α (u x) + m • u x)
    (w : VariableChange C) (ht : w.map t = 1)
    (he : w.map C.toSubring.subtype • V = F) :
    ∃ γ : AddMonoid.End F.toAffine.Point, TraceRationalMap γ ∧
      ∀ x, u (γ x) = α (u x) := by
  let f := traceChangeTo V (w.map C.toSubring.subtype) F he
  let φ : AddMonoid.End F.toAffine.Point := f.comp q
  have hf : TraceRationalMap φ := trace_rational_between_auto q f rat
    (trace_change_to_rational V (w.map C.toSubring.subtype) F he)
  refine ⟨φ - (m : AddMonoid.End F.toAffine.Point), ?_, ?_⟩
  · obtain ⟨b,hb⟩ := (trace_end_ring_image F.toAffine _).mp hf
    apply (trace_end_ring_image F.toAffine _).mpr
    exact ⟨b - (m : traceEndRing F.toAffine), by rw [map_sub, map_intCast, hb]⟩
  · intro x
    have eq : u (f (q x)) = r (q x) :=
      trace_change_to_residue (B := ↥C) C.toSubring.subtype t V F Y w ht he r u rv ru (q x)
    change u (f (q x) - (m : AddMonoid.End F.toAffine.Point) x) = _
    rw [AddMonoid.End.intCast_apply, map_sub, map_zsmul, eq, compat, add_sub_cancel_right]

#print axioms deuring72_quotient_action

end Q484.CrystalFull
