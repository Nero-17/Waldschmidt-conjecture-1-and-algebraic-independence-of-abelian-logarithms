import Q484.JointCrystal.Entry75IntegralMap
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def entry75DeuringScheme (K : Type) [Field K] [DecidableEq K]
    {L : Type} [Field L] [DecidableEq L] (p : ℕ) (Y : WeierstrassCurve L)
    [Y.IsElliptic] (a : AddMonoid.End Y.toAffine.Point) : Prop :=
  ∃ B : ValuationSubring K, CharP (ResidueField B) p ∧ ∃ d : DecidableEq (ResidueField B),
    letI := d
    ∃ (σ : L ≃+* ResidueField B) (W : WeierstrassCurve B)
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (_ : W.IsElliptic) (he : E.IsElliptic) (hd : D.IsElliptic),
      letI := he
      letI := hd
      ∃ (hE : W.map B.toSubring.subtype = E) (hD : W.map (residue B) = D),
      ∃ (β : AddMonoid.End D.toAffine.Point)
        (v : WeierstrassCurve.VariableChange (ResidueField B)) (eq : Y.map σ.toRingHom = v • D),
        entry75IntegralMap B W.toAffine E D hE.symm hD.symm β ∧
        ∀ x, traceChangePoint D v (β x) =
          entry75ResiduePoints σ Y (v • D) eq (a ((entry75ResiduePoints σ Y (v • D) eq).symm
            (traceChangePoint D v x)))

theorem entry75DeuringScheme.atSomePlace {K k L : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    [Field k] [Field L] [DecidableEq L] (p : ℕ)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* L) (Y : WeierstrassCurve L) [Y.IsElliptic]
    (a : AddMonoid.End Y.toAffine.Point)
    (hV : V.map i = Y) (graph : represents Y (MvPolynomial.map i ∘ T) a)
    (nz : a ≠ 0) (geometry : entry75DeuringScheme K p Y a) : AtSomePlace (K := K) p V T := by
  obtain ⟨B,hp,dec,σ,W,E,D,hw,he,hd,hE,hD,β,v,eq,extension,ident⟩ := geometry
  letI := dec
  letI := hw
  letI := he
  letI := hd
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨e,act,_⟩ := transport_actual_change D v
  let c := entry75ResiduePoints σ Y (v • D) eq
  have hb : β ≠ 0 := by
    intro hz
    apply nz
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,hy⟩ := e.surjective (c x)
    have h := ident y
    change traceChangePoint D v (β y) = c (a (c.symm (traceChangePoint D v y))) at h
    rw [← act, ← act, hz] at h
    change e 0 = c (a (c.symm (e y))) at h
    rw [map_zero, hy, AddEquiv.symm_apply_apply] at h
    change a x = 0
    exact c.injective (h.symm.trans (map_zero c).symm)
  obtain ⟨α,U,g,s⟩ := entry75IntegralMap.graph B W.toAffine E D hE.symm hD.symm β hb extension
  exact entry75DeuringAt p V T i Y a hV graph B σ W E D hE hD α β U g s v eq ident

#print axioms entry75DeuringScheme.atSomePlace
end Q484.JointCrystal
