import Q484.CrystalFull.LiftChart
import Q484.CrystalFull.LiftFamily
import Q484.CrystalFull.LiftValuation
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial
universe u

/-- Affine coordinates of an integral morphism on one principal open
meeting the special fibre. No choice of a common field or reduction
homomorphism is included in these data. -/
structure IntegralMorphismChart {K : Type u} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point) where
  poly : MvPolynomial Bool B
  A : Type u
  [ring : CommRing A]
  [base : Algebra B A]
  [coord : Algebra W.CoordinateRing A]
  [tower : IsScalarTower B W.CoordinateRing A]
  [loc : IsLocalization.Away (aeval (traceRingCoords W) poly) A]
  S : Bool → A
  Y : Bool → A
  hx : S false = pdLocX W A
  hy : S true = pdLocY W A
  t : D.toAffine.Point
  ht : t ≠ 0
  htd : eval (affineCoords D.toAffine t) (MvPolynomial.map (residue B) poly) ≠ 0
  gen : TraceChartAction (B := ↥B) B.toSubring.subtype S Y E E a
  spec : TraceChartAction (residue B) S Y D D b

attribute [instance] IntegralMorphismChart.ring IntegralMorphismChart.base
  IntegralMorphismChart.coord IntegralMorphismChart.tower IntegralMorphismChart.loc

theorem common_number_field_of_charts {K : Type u} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [DecidableEq K] {I : Type*} [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (b : ∀ i, AddMonoid.End (D i).toAffine.Point)
    (ns : ∀ i (n : ℤ), ∃ y, b i y ≠ n • y)
    (W : I → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i)
    (hd : ∀ i, (W i).map (residue B) = D i)
    (chart : ∀ i, IntegralMorphismChart B (W i).toAffine (E i) (D i) (a i) (b i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, (∀ n : ℤ, ∃ x, a i x ≠ n • x) ∧
      (∃ r : (E i).toAffine.Point →+ (D i).toAffine.Point, Function.Surjective r ∧
        affineReduction B.toSubring.subtype (residue B) (E i).toAffine (D i).toAffine r ∧
        ∀ z, r (a i z) = b i (r z)) ∧
      ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F)),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E i ∧
        V.map ((residue B).comp j) = D i ∧
        represents (E i) (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) (a i) ∧
        represents (D i) (MvPolynomial.map ((residue B).comp j) ∘ U) (b i) := by
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : ∀ i, Infinite (D i).toAffine.Point := fun i => infinite_affine_points (D i).toAffine
  choose r surj red using fun i => reduction_chart_exists B (W i) (E i) (D i) (he i) (hd i)
  have graphs (i : I) := graph_of_model_chart B (W i).toAffine
    (aeval (traceRingCoords (W i).toAffine) (chart i).poly) (chart i).A
    (chart i).S (chart i).Y (chart i).hx (chart i).hy (E i) (D i)
    (he i).symm (hd i).symm (a i) (b i) (chart i).poly rfl (chart i).t
    (chart i).ht (chart i).htd (chart i).gen (chart i).spec
  obtain ⟨F,hF,hL,h⟩ := common_field_and_nonscalar B.toSubring (residue B)
    (fun x => (residue_ne_zero_iff_isUnit x).mp) L E D a b ns r surj red
    (fun i => by
      obtain ⟨T,ga,gb⟩ := graphs i
      exact ⟨W i,T,inferInstance,he i,hd i,ga,gb⟩)
  exact ⟨F,hF,hL,fun i => ⟨(h i).2.1,⟨r i,surj i,red i,(h i).1⟩,(h i).2.2⟩⟩

end Q484.CrystalFull
