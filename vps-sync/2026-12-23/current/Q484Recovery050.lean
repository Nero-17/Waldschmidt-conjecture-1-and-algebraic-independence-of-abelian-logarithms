import Q484Recovery053
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial Filter
set_option maxHeartbeats 4800000
theorem recovery050CommonPower {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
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
    (coords : ∀ x y (h : U.toAffine.Nonsingular x y),
      ∃ h' : U.toAffine.Nonsingular (x^p) (y^p),
        b (.some (x := x) (y := y) h) = .some (x := x^p) (y := y^p) h') :
    (∀ z, b z = 0 ↔ z = 0) ∧
    ∃ T : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents U (MvPolynomial.map (residue B) ∘ T) b ∧
      (∀ᶠ z in cofinite, ∀ j : Bool,
        eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j))) ≠ 0 ∧
        eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (false,j))) =
        (affineCoords U.toAffine z j)^p *
          eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j)))) ∧
      (∀ z, r (a z) = b (r z)) ∧
      represents U (fun t => if t.1 then 1 else (X t.2)^p) b := by
  obtain ⟨hz, hcoords⟩ := recovery056Coordinates U b p coords
  have power := recovery053Graph U b p hcoords

  obtain ⟨T,ga,gb,_,_⟩ := actualCommonGraph B W d A S Y hx hy E U he hu a b D hd t ht htd gen spec r surj chart
  have both : ∀ᶠ z in cofinite, ∀ j : Bool,
      eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j))) ≠ 0 ∧
      eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (false,j))) =
      (affineCoords U.toAffine z j)^p *
        eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j))) := by
    unfold represents at gb power
    filter_upwards [gb,power] with z hg hp
    intro j
    have ne : eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j))) ≠ 0 :=
      hg.2.1 j
    refine ⟨ne,(div_eq_iff ne).mp ?_⟩
    exact (hg.2.2.2 j).symm.trans (by simpa using hp.2.2.2 j)
  refine ⟨hz,T,ga,gb,both,?_⟩
  apply actualGraphPower (R := ↥B) p B.toSubring.subtype
    (fun _ _ h => Subtype.ext h) (residue B) (fun _ h => (residue_ne_zero_iff_isUnit _).mp h)
    E U r surj chart a b T ga gb
  exact both.mono fun _ h j => (h j).2

#print axioms recovery050CommonPower
end Q484.CrystalFull
