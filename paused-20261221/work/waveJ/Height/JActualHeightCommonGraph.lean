import JActualHeightTranslatedCover
import Q484.CrystalFull.LiftChart
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial Filter
set_option maxHeartbeats 4800000

theorem actualCommonGraph {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B) (d : W.CoordinateRing)
    (A : Type*) [CommRing A] [Algebra B A] [Algebra W.CoordinateRing A]
    [IsScalarTower B W.CoordinateRing A] [IsLocalization.Away d A]
    (S Y : Bool → A) (hx : S false = pdLocX W A) (hy : S true = pdLocY W A)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic] [Infinite U.toAffine.Point]
    (he : E = W.map B.toSubring.subtype) (hu : U = W.map (residue B))
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End U.toAffine.Point)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : U.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords U.toAffine t) (MvPolynomial.map (residue B) D) ≠ 0)
    (gen : TraceChartAction (B := ↥B) B.toSubring.subtype S Y E E a)
    (spec : TraceChartAction (residue B) S Y U U b)
    (r : E.toAffine.Point →+ U.toAffine.Point) (surj : Function.Surjective r)
    (chart : affineReduction (B.toSubring.subtype : (↥B) →+* K) (residue B) E.toAffine U.toAffine r) :
    ∃ T : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents U (MvPolynomial.map (residue B) ∘ T) b ∧
      (∀ z, r (a z) = b (r z)) ∧
      ∀ x : U.toAffine.Point, ∃ y : U.toAffine.Point, ∀ z ∈ ({y,x+y} : Set U.toAffine.Point),
        ∀ j : Bool, eval (affineCoords U.toAffine z)
          (MvPolynomial.map (residue B) (T (true,j))) ≠ 0 := by
  obtain ⟨T,ga,gb⟩ := graph_of_model_chart B W d A S Y hx hy E U he hu a b D hd t ht htd gen spec
  refine ⟨T,ga,gb,?_,?_⟩
  · exact reduction_from_graphs (R := ↥B) B.toSubring.subtype (fun _ _ h => Subtype.ext h) (residue B)
      (fun _ h => (residue_ne_zero_iff_isUnit _).mp h) E U r surj chart a b T ga gb
  · intro x
    obtain ⟨y,h⟩ := actualTranslatedCover (residue B) U T b gb x
    exact ⟨y,fun z hz j => ((h z hz).2.2 j).1⟩
end Q484.CrystalFull


