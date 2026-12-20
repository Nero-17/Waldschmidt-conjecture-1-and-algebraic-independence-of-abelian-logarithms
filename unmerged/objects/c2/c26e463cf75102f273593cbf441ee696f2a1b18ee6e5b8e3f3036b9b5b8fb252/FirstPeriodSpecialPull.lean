import Q484.MixedSlots.FirstPeriodSpecialCoords
import Q484.MixedSlots.FirstPeriodVeluPull
import Q484.MixedSlots.FirstPeriodSpecialKernel
import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem firstPeriodSpecialPull {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (sep : ∀ h : H, h ≠ 0 → r h.val ≠ 0)
    (φ : E.toAffine.Point →+ W.toAffine.Point) (hk : φ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W.toAffine (φ P) false =
        (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false ∧
      affineCoords W.toAffine (φ P) true = ∑ h : H, affineCoords E.toAffine (P+h.val) true)
    (q : D.toAffine.Point →+ T.toAffine.Point) (comm : ∀ P, q (r P) = s (φ P))
    [Infinite k] [IsAlgClosed k] [DecidableEq D.toAffine.FunctionField]
    [DecidableEq T.toAffine.FunctionField] [Finite q.ker]
    (A : TraceAtlas D.toAffine) (B : TraceAtlas T.toAffine) :
    let C := ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false
    ∃ p : T.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField,
      tracePullEval A q p ∧
      p (traceGenericX T.toAffine) =
        (∑ h : H, A.τ (r h.val) (traceGenericX D.toAffine)) -
          algebraMap k D.toAffine.FunctionField C ∧
      p (traceGenericY T.toAffine) =
        ∑ h : H, A.τ (r h.val) (traceGenericY D.toAffine) := by
  intro C
  refine firstPeriodVeluPull A B q (fun h : H => r h.val) C ?_
  intro y hy
  refine firstPeriodSpecialCoords i π E W D T r s hr hs sur H sep φ hk coords q comm y ?_
  rintro ⟨x,hx,eq⟩
  exact hy ⟨⟨x,hx⟩,eq⟩

#print axioms firstPeriodSpecialPull
end Q484.MixedSlots
