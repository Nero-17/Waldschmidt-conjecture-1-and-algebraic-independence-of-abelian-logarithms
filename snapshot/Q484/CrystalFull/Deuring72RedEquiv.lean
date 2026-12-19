import Q484.Crystal.TraceValuationModel
import Q484.Crystal.TraceResidueClosed
import Q484.CrystalFull.ResiduePoint

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

set_option maxHeartbeats 1600000 in
theorem deuring72_red_equiv {L k : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    [Field k] [DecidableEq k] (C : ValuationSubring L) (e : ResidueField C ≃+* k)
    (U : WeierstrassCurve C) [U.IsElliptic] (F : WeierstrassCurve L) [F.IsElliptic]
    (Y : WeierstrassCurve k) [Y.IsElliptic] (gf : U.map C.toSubring.subtype = F)
    (sy : U.map (e.toRingHom.comp (residue C)) = Y) :
    ∃ u : F.toAffine.Point →+ Y.toAffine.Point, Function.Surjective u ∧
      TracePointResidue (B := ↥C) C.toSubring.subtype
        (e.toRingHom.comp (residue C)) F Y u := by
  classical
  subst Y
  haveI := trace_residue_closed C
  let D := U.map (residue C)
  obtain ⟨r, onto, hr⟩ := trace_valuation_reduction_of_model C U F D gf.symm rfl
  let g := point_conjugacy e D
  refine ⟨g.toAddMonoidHom.comp r, g.surjective.comp onto, ?_⟩
  constructor
  · change g (r .zero) = .zero
    rw [hr.origin]
    rfl
  · intro x y h hn
    change g (r (.some x y h)) = .zero
    rw [hr.nonintegral x y h hn]
    rfl
  · intro a b h
    obtain ⟨hd, eq⟩ := hr.integral a b h
    refine ⟨(D.toAffine.map_nonsingular e.toRingHom.injective _ _).mpr hd, ?_⟩
    exact congrArg g eq

end Q484.CrystalFull
