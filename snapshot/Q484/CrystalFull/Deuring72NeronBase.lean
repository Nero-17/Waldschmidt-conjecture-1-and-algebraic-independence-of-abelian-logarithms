import Q484.CrystalFull.LiftMarking
import Q484.Crystal.TraceLinearEquiv

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve IsLocalRing

theorem deuring72_change_base {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : VariableChange R) (V : WeierstrassCurve R) :
    (w • V).map f = w.map f • V.map f := by
  rw [variableChange_def, variableChange_def]
  ext <;> simp [WeierstrassCurve.map, VariableChange.map, map_ofNat]

theorem deuring72_neron_models {K : Type*} [Field K]
    (B : ValuationSubring K) (V W : WeierstrassCurve B) (v : VariableChange K)
    (eq : v • V.map B.toSubring.subtype = W.map B.toSubring.subtype)
    (w : VariableChange B) (lift : w.map B.toSubring.subtype = v) :
    w • V = W ∧ w.map (residue B) • V.map (residue B) = W.map (residue B) := by
  have h : (w • V).map B.toSubring.subtype = W.map B.toSubring.subtype := by
    rw [deuring72_change_base, lift, eq]
  have hm : w • V = W := by
    rw [WeierstrassCurve.ext_iff] at h ⊢
    exact ⟨Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext h.2.2.1,
      Subtype.ext h.2.2.2.1, Subtype.ext h.2.2.2.2⟩
  exact ⟨hm, by rw [← deuring72_change_base, hm]⟩

set_option maxHeartbeats 900000 in
theorem deuring72_neron_specialization
    {R L k : Type*} [CommRing R] [Field L] [Field k]
    [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (i : R →+* L) (r : R →+* k) (w : VariableChange R)
    (E F : WeierstrassCurve L) [E.IsElliptic]
    (D Y : WeierstrassCurve k) [D.IsElliptic]
    (gen : w.map i • E = F) (spec : w.map r • D = Y)
    (red : E.toAffine.Point → D.toAffine.Point)
    (red' : F.toAffine.Point → Y.toAffine.Point)
    (h : TracePointResidue i r E D red) (h' : TracePointResidue i r F Y red')
    (x : E.toAffine.Point) :
    red' (traceChangeTo E (w.map i) F gen x) = traceChangeTo D (w.map r) Y spec (red x) ∧
    (red x = 0 ↔ red' (traceChangeTo E (w.map i) F gen x) = 0) := by
  subst F
  subst Y
  have comm := change_commutes_with_reduction i r E D w red red' h h' x
  refine ⟨comm, ?_⟩
  change red x = 0 ↔ red' (traceChangePoint E (w.map i) x) = 0
  rw [comm]
  cases red x with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some => simp [traceChangePoint]

#print axioms deuring72_neron_models
#print axioms deuring72_neron_specialization


end Q484.CrystalFull
