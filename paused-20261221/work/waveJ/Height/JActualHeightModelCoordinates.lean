import JActualHeightModelPower
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial Filter
set_option maxHeartbeats 4800000
theorem actualModelCoordinates {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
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
    (chart : affineReduction (B.toSubring.subtype : (↥B) →+* K) (residue B) E.toAffine U.toAffine r)
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    (coords : ∀ z ≠ 0, b z ≠ 0 ∧ ∀ j : Bool, affineCoords U.toAffine (b z) j = (affineCoords U.toAffine z j)^p) :
    ∃ T : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents U (MvPolynomial.map (residue B) ∘ T) b ∧
      (∀ᶠ z in cofinite, ∀ j : Bool,
        eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (false,j))) =
        (affineCoords U.toAffine z j)^p *
          eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j)))) ∧
      (∀ z, r (a z) = b (r z)) ∧
      represents U (fun t => if t.1 then 1 else (X t.2)^p) b := by
  apply actualModelPower B W d A S Y hx hy E U he hu a b D hd t ht htd gen spec r surj chart p
  unfold represents
  have hne : ∀ᶠ z : U.toAffine.Point in cofinite, z ≠ 0 := by
    change Set.Finite {z : U.toAffine.Point | ¬ z ≠ 0}
    simpa using (Set.finite_singleton (0 : U.toAffine.Point))
  filter_upwards [hne] with z hz
  obtain ⟨hb,hc⟩ := coords z hz
  refine ⟨hz,?_,hb,?_⟩
  · intro j
    simp
  · intro j
    simpa using hc j
end Q484.CrystalFull
