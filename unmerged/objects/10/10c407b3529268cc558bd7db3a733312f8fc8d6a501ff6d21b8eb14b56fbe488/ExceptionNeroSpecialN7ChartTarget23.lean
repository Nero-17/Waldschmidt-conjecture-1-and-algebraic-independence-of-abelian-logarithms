import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23
import Q484.Crystal.ExceptionNeroFirstVeluMarkedRat23
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem specialN7ChartTarget23 {R K k : Type} [CommRing R] [Field K] [Field k]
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
    (j : Fin 4) (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    [Infinite T.toAffine.Point] [Infinite U.toAffine.Point]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [LocallyOfFiniteType A.hom]
    [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
    (chart : Over.mk (Spec.algebraMap k T.toAffine.CoordinateRing) ⟶ A) [IsOpenImmersion chart.left]
    (image : Set.range chart.left = {(1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A).left (IsLocalRing.closedPoint k)}ᶜ)
    (lawChart : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints T.toAffine) chart (traceImageComplement chart image))
      ∀ {x y u T.toAffine : k} (p : T.toAffine.Nonsingular x y) (q : T.toAffine.Nonsingular u T.toAffine),
        x ≠ u → i (Point.some x y p + Point.some u T.toAffine q) =
          i (Point.some x y p) * i (Point.some u T.toAffine q))
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.IsReduced Z.left] [IsSeparated Z.hom]
    (chart₂ : Over.mk (Spec.algebraMap k U.toAffine.CoordinateRing) ⟶ Z) [IsOpenImmersion chart₂.left]
    (image₂ : Set.range chart₂.left = {(1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z).left (IsLocalRing.closedPoint k)}ᶜ)
    (law₂ : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints U.toAffine) chart₂ (traceImageComplement chart₂ image₂))
      ∀ {x y u T.toAffine : k} (p : U.toAffine.Nonsingular x y) (q : U.toAffine.Nonsingular u T.toAffine),
        x ≠ u → i (Point.some x y p + Point.some u T.toAffine q) =
          i (Point.some x y p) * i (Point.some u T.toAffine q)) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify same).trans (specialN7Pick spec U hu ss z)
    (∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0) →
    ∃ (b : T.toAffine.Point ≃+ U.toAffine.Point) (n : A ≅ Z),
      TraceRationalMap b.toAddMonoidHom ∧ TraceRationalMap b.symm.toAddMonoidHom ∧
      (∀ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A,
        (traceCurveChord U.toAffine chart₂ image₂ law₂ (x ≫ n.hom)).toAdd =
          b (traceCurveChord T.toAffine chart image lawChart x).toAdd) ∧
      ∀ (r' : E.toAffine.Point →+ D.toAffine.Point) (s' : W.toAffine.Point →+ T.toAffine.Point),
      TracePointResidue i π E D r' → TracePointResidue i π W T s' →
      ∀ P, b (s' (φ P)) = (firstQuotientArrow (2 * specialN7ZetaEnd U hu + 1) (specialN7JEnd U hu a ha) j).val (src (r' P)) := by
  classical
  intro ζ J β src hH
  obtain ⟨b, hb, hi, marked⟩ :=
    firstVeluMarkedRat23 i π E W D T r s hr hs sur H good φ hk coords law U hu a ha
      spec ss z same j count mul hH
  obtain ⟨n, hn⟩ := traceChartIso23 T.toAffine chart image lawChart U.toAffine
    chart₂ image₂ law₂ b hb hi
  exact ⟨b, n, hb, hi, hn, marked⟩

#print axioms specialN7ChartTarget23
end Q484.Crystal.NeroFirstCopy
