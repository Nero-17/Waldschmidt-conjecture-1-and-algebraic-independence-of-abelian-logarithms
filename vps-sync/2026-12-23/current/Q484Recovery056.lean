import JActualHeightModelCoordinates
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial Filter
set_option maxHeartbeats 4800000
theorem recovery056Coordinates {k : Type*} [Field k] [DecidableEq k]
    (U : WeierstrassCurve k) [U.IsElliptic] (b : AddMonoid.End U.toAffine.Point) (p : ℕ)
    (coords : ∀ x y (h : U.toAffine.Nonsingular x y),
      ∃ h' : U.toAffine.Nonsingular (x^p) (y^p),
        b (.some (x := x) (y := y) h) = .some (x := x^p) (y := y^p) h') :
    (∀ z, b z = 0 ↔ z = 0) ∧
    (∀ z ≠ 0, b z ≠ 0 ∧ ∀ j : Bool, affineCoords U.toAffine (b z) j =
      (affineCoords U.toAffine z j)^p) := by
  have formula : ∀ z ≠ 0, b z ≠ 0 ∧ ∀ j : Bool, affineCoords U.toAffine (b z) j =
      (affineCoords U.toAffine z j)^p := by
    intro z hz
    cases z with
    | zero => exact (hz rfl).elim
    | @some x y h =>
      obtain ⟨hpow, heq⟩ := coords x y h
      rw [heq]
      refine ⟨?_, ?_⟩
      · intro hzero
        cases hzero
      · intro j
        cases j <;> rfl
  refine ⟨?_, formula⟩
  intro z
  constructor
  · intro h
    by_contra hz
    exact (formula z hz).1 h
  · rintro rfl
    exact map_zero b

theorem recovery056Model {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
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
        eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (false,j))) =
        (affineCoords U.toAffine z j)^p *
          eval (affineCoords U.toAffine z) (MvPolynomial.map (residue B) (T (true,j)))) ∧
      (∀ z, r (a z) = b (r z)) ∧
      represents U (fun t => if t.1 then 1 else (X t.2)^p) b := by
  obtain ⟨hz, hcoords⟩ := recovery056Coordinates U b p coords
  exact ⟨hz, actualModelCoordinates B W d A S Y hx hy E U he hu a b D hd t ht htd gen spec r surj chart p hcoords⟩

#print axioms recovery056Model
end Q484.CrystalFull
