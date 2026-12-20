import Q484.Crystal.ExceptionNeroFirstVeluPair
import Q484.Crystal.TraceResidueMap

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluTarget {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]

    (good : ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (φ : E.toAffine.Point →+ W.toAffine.Point) (hk : φ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W.toAffine (φ P) false =
        (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false ∧
      affineCoords W.toAffine (φ P) true = ∑ h : H, affineCoords E.toAffine (P+h.val) true)
    [Infinite D.toAffine.Point]
    [Infinite k] [IsAlgClosed k] [DecidableEq D.toAffine.FunctionField]
    [DecidableEq T.toAffine.FunctionField]
    [CharP k 3] [PerfectRing k 3] [CharP D.toAffine.FunctionField 3]
    (law : TraceGenericFiber k) (A : TraceAtlas D.toAffine) (B : TraceAtlas T.toAffine)
    (U : WeierstrassCurve k) [U.IsElliptic] [DecidableEq U.toAffine.FunctionField]
    (C : TraceAtlas U.toAffine) (β : U.toAffine.Point →+ U.toAffine.Point)
    (src : D.toAffine.Point ≃+ U.toAffine.Point)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (j : Fin 4) (order : Nat.card β.ker = firstDenominator j ^ 2)
    [CharP U.toAffine.FunctionField 3]
    (adj : U.toAffine.Point →+ U.toAffine.Point)
    (pair : ∀ P, β (adj P) = (firstDenominator j ^ 2) • P)
    (rb : TraceRationalMap β) (ra : TraceRationalMap adj)
    (rs : TraceRationalMap src.toAddMonoidHom)
    (ri : TraceRationalMap src.symm.toAddMonoidHom)
    (mul : TraceMultiplyDegree 3 U.toAffine) :
    ∃ b : T.toAffine.Point ≃+ U.toAffine.Point,
      ∀ (r' : E.toAffine.Point →+ D.toAffine.Point) (s' : W.toAffine.Point →+ T.toAffine.Point),
      TracePointResidue i π E D r' → TracePointResidue i π W T s' →
      ∀ P, b (s' (φ P)) = β (src (r' P)) := by
  obtain ⟨q,p,b,v,_,_,_,_,_,_,_,_,mark,_⟩ :=
    firstVeluPair i π E W D T r s hr hs sur H good φ hk coords law A B U C β src hH j order
      adj pair rb ra rs ri mul
  refine ⟨b, ?_⟩
  intro r' s' hr' hs' P
  have er : r' P = r P := congrFun (TracePointResidue.unique i π hr' hr) P
  have es : s' (φ P) = s (φ P) := congrFun (TracePointResidue.unique i π hs' hs) (φ P)
  rw [er, es]
  exact mark P

#print axioms firstVeluTarget
end Q484.Crystal.NeroFirstCopy
