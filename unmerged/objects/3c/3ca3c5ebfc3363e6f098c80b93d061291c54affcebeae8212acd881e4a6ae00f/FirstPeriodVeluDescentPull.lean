import Q484.MixedSlots.FirstPeriodSpecialPull
import Q484.MixedSlots.FirstPeriodVeluFiber
import Q484.MixedSlots.FirstPeriodSpecialDescent

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem firstPeriodVeluDescentPull {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (bound : H ≤ killedBy 4900 E.toAffine.Point)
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
    (A : TraceAtlas D.toAffine) (B : TraceAtlas T.toAffine) :
    let C := ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false
    ∃ (q : D.toAffine.Point →+ T.toAffine.Point), ∃ p : T.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField,
      (∀ P, q (r P) = s (φ P)) ∧ q.ker = H.map r ∧
      Finite q.ker ∧ Nat.card q.ker = Nat.card H ∧ tracePullEval A q p ∧
      p (traceGenericX T.toAffine) =
        (∑ h : H, A.τ (r h.val) (traceGenericX D.toAffine)) -
          algebraMap k D.toAffine.FunctionField C ∧
      p (traceGenericY T.toAffine) =
        ∑ h : H, A.τ (r h.val) (traceGenericY D.toAffine) := by
  intro C
  obtain ⟨sep,outside⟩ := firstPeriodSpecialInputs r H bound good
  obtain ⟨q,comm,hq⟩ := firstPeriodSpecialDescent i π E W D T r s hr hs sur H sep φ hk coords outside
  obtain ⟨fin,card⟩ := firstPeriodVeluKernelCard H r q hq sep
  letI : Finite q.ker := fin
  obtain ⟨p,ev,hx,hy⟩ := firstPeriodSpecialPull i π E W D T r s hr hs sur H sep φ hk coords q comm A B
  exact ⟨q,p,comm,hq,fin,card,ev,hx,hy⟩

#print axioms firstPeriodVeluDescentPull
end Q484.MixedSlots
