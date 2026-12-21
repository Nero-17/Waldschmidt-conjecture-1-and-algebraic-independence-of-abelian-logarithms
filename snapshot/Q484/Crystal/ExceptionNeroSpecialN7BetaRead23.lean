import Q484.Crystal.ExceptionNeroSpecialN7CanonicalArrow23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine

theorem specialN7BetaRead23 {R K L : Type} [CommRing R] [Field K] [Field L]
    [DecidableEq K] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (i : R →+* K) (π : R →+* L)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve L) [D.IsElliptic] [T.IsElliptic]
    (D₀ : WeierstrassCurve.Affine L) [D₀.IsElliptic]
    (ζ j : traceEndRing D₀) (l : Fin 4)
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (q : E.toAffine.Point →+ W.toAffine.Point)
    (src : D.toAffine.Point ≃+ D₀.Point) (dst : T.toAffine.Point ≃+ D₀.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (canonical : ∀ (r' : E.toAffine.Point →+ D.toAffine.Point)
        (s' : W.toAffine.Point →+ T.toAffine.Point),
      TracePointResidue i π E D r' → TracePointResidue i π W T s' →
      ∀ z, dst (s' (q z)) =
        firstPeriodPointMaps j.val (firstPeriodPointW ζ.val) l (src (r' z))) :
    ∀ z, dst (s (q z)) = (firstQuotientArrow (2*ζ+1) j l).val (src (r z)) := by
  intro z
  rw [← specialN7CanonicalArrow23 D₀ ζ j l]
  exact canonical r s hr hs z

#print axioms specialN7BetaRead23
end Q484.Crystal.NeroFirstCopy
