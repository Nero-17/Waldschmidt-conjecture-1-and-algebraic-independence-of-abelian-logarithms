import Q484.JointCrystal.Entry75DeuringChange
import Q484.JointCrystal.Entry75ReductionGraph
import Q484.CrystalFull.LiftSomePlace

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 2200000

theorem entry75DeuringAt {K k L : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [Field k] [Field L] [DecidableEq L] (p : ℕ)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* L) (Y : WeierstrassCurve L) [Y.IsElliptic]
    (a : AddMonoid.End Y.toAffine.Point)
    (hV : V.map i = Y) (graph : represents Y (MvPolynomial.map i ∘ T) a)
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) p]
    (σ : L ≃+* ResidueField B) (W : WeierstrassCurve B) [W.IsElliptic]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (hE : W.map B.toSubring.subtype = E) (hD : W.map (residue B) = D)
    (α : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (U : Bool × Bool → MvPolynomial Bool B)
    (gen : represents E (MvPolynomial.map B.toSubring.subtype ∘ U) α)
    (spec : represents D (MvPolynomial.map (residue B) ∘ U) β)
    (v : WeierstrassCurve.VariableChange (ResidueField B))
    (eq : Y.map σ.toRingHom = v • D)
    (ident : ∀ x, traceChangePoint D v (β x) =
      entry75ResiduePoints σ Y (v • D) eq (a ((entry75ResiduePoints σ Y (v • D) eq).symm
        (traceChangePoint D v x)))) :
    AtSomePlace (K := K) p V T := by
  obtain ⟨h, c, hc, comm⟩ := entry75ResidueGraph σ Y (v • D) i V T a hV graph eq
  obtain ⟨red,rule,compat⟩ := entry75ReductionGraph B W E D hE hD α β U gen spec
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨e,act,linear,_⟩ := transport_actual_change D v
  refine ⟨B, inferInstance, inferInstance, ⟨{
    embedding := σ.toRingHom.comp i
    target := v • D
    goodTarget := inferInstance
    equation := h
    action := c
    graph := hc
    model := W
    good := inferInstance
    generic := E
    special := D
    goodGeneric := inferInstance
    goodSpecial := inferInstance
    he := hE
    hd := hD
    marking := e
    linear := linear
    lift := α
    rational := rational_of_graph E α _ gen
    reduction := red
    residueRule := rule
    commutes := ?_
  }⟩⟩
  intro z
  rw [compat, act, act, ident, ← comm, AddEquiv.apply_symm_apply]

#print axioms entry75DeuringAt
end Q484.JointCrystal
