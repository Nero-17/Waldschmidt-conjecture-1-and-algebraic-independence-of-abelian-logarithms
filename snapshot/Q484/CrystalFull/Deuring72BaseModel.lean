import Q484.CrystalFull.Deuring72Residue
import Q484.CrystalFull.Deuring72LocalModel

namespace Q484.CrystalFull
open IsLocalRing WeierstrassCurve

theorem deuring72_base_model {K L : Type*} [Field K] [Field L]
    (C : ValuationSubring L) (φ : K →+* L)
    (t : C →+* ResidueField (C.comap φ))
    (compat : ∀ a : C.comap φ, t (deuring72_inclusion C φ a) = residue _ a)
    (W : WeierstrassCurve (C.comap φ)) [W.IsElliptic]
    (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField (C.comap φ)))
    (ge : W.map (C.comap φ).toSubring.subtype = E)
    (sp : W.map (residue (C.comap φ)) = D) :
    let A := W.map (deuring72_inclusion C φ)
    A.IsElliptic ∧ A.map C.toSubring.subtype = E.map φ ∧ A.map t = D := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact congrArg (fun X : WeierstrassCurve K => X.map φ) ge
  · change (W.map (deuring72_inclusion C φ)).map t = D
    rw [WeierstrassCurve.map_map,
      show t.comp (deuring72_inclusion C φ) = residue (C.comap φ) from RingHom.ext compat, sp]

#print axioms deuring72_base_model

end Q484.CrystalFull
