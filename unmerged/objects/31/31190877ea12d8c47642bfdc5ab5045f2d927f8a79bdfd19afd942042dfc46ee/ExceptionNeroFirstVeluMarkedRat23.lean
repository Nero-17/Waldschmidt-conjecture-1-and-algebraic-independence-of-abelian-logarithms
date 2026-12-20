import Q484.Crystal.ExceptionNeroSpecialN7BetaRead23
import Q484.Crystal.ExceptionNeroFirstVeluCanonicalRat23
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluMarkedRat23 {R K k : Type} [CommRing R] [Field K] [Field k]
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
    (law : TraceGenericFiber k)
    (U : WeierstrassCurve k) [U.IsElliptic] (hu : U = ⟨0,0,0,-1,0⟩)
    (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (same : D = spec z)
    (j : Fin 4) (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify same).trans (specialN7Pick spec U hu ss z)
    (∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0) →
    ∃ b : T.toAffine.Point ≃+ U.toAffine.Point,
      TraceRationalMap b.toAddMonoidHom ∧ TraceRationalMap b.symm.toAddMonoidHom ∧
      ∀ (r' : E.toAffine.Point →+ D.toAffine.Point) (s' : W.toAffine.Point →+ T.toAffine.Point),
      TracePointResidue i π E D r' → TracePointResidue i π W T s' →
      ∀ P, b (s' (φ P)) = (firstQuotientArrow (2 * specialN7ZetaEnd U hu + 1) (specialN7JEnd U hu a ha) j).val (src (r' P)) := by
  classical
  intro ζ J β src hH
  obtain ⟨b, rb, ri, mark⟩ :=
    firstVeluCanonicalRat23 i π E W D T r s hr hs sur H good φ hk coords law U hu a ha
      spec ss z same j count mul hH
  refine ⟨b, rb, ri, ?_⟩
  intro r' s' hr' hs'
  exact specialN7BetaRead23 i π E W D T U.toAffine (specialN7ZetaEnd U hu)
    (specialN7JEnd U hu a ha) j r' s' φ src b hr' hs' mark

#print axioms firstVeluMarkedRat23
end Q484.Crystal.NeroFirstCopy
