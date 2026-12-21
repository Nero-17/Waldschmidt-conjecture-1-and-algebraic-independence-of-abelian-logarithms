import Q484.Rank.D11Degree24

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

theorem d11DegreeAnnihilator24 (P : AbelianVariety ℚ) (desc : d11ClosedDescent P) (flat : P.MilneFiniteFlat)
    (milne : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsFinite a.left ∧ Flat a.left ∧ Surjective a.left ∧
        ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (y : P.variety.left),
          a ≫ u = W.multiplication (a.left.finrank y)) :
    rationalAnnihilators P (AlgebraicClosure ℚ) :=
  d11_product_annihilators P desc (d11ProductDegree24 P milne) flat

#print axioms d11DegreeAnnihilator24
end Q484.Rank
