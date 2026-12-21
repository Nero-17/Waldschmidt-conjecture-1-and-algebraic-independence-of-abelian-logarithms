import JActualHeightFiniteTranslate
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4500000

theorem actualTranslateQuotient {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (x : I → D.toAffine.Point) :
    ∃ y : D.toAffine.Point, ∀ z ∈ insert y (Set.range fun i => x i + y),
      z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
        eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
        ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
          ∃ u : Rˣ, (u : R) = eval t (U (true,j)) ∧
            ∀ (J L : Ideal R) (hle : J ≤ L),
              IsUnit (Ideal.Quotient.mk J (eval t (U (true,j)))) ∧
              IsUnit (Ideal.Quotient.mk L (eval t (U (true,j)))) ∧
              Ideal.Quotient.factor hle
                (Ideal.Quotient.mk J (eval t (U (false,j))) *
                  Ideal.Quotient.mk J (↑(u⁻¹) : R)) =
                Ideal.Quotient.mk L (eval t (U (false,j))) *
                  Ideal.Quotient.mk L (↑(u⁻¹) : R) := by
  obtain ⟨y,hy⟩ := actualFiniteTranslate D U b gb x
  refine ⟨y,?_⟩
  intro z hz
  obtain ⟨hn,hb,hj⟩ := hy z hz
  refine ⟨hn,hb,?_⟩
  intro j
  refine ⟨(hj j).1,?_⟩
  intro t ht
  have hd := (hj j).2 t ht
  refine ⟨hd.unit,hd.unit_spec,?_⟩
  intro J L hle
  refine ⟨hd.map (Ideal.Quotient.mk J), hd.map (Ideal.Quotient.mk L),?_⟩
  rw [map_mul]
  rfl
end Q484.CrystalFull
