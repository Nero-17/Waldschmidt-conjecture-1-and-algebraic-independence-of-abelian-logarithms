import Q484.Rank.D11ProductLeft23

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

/-- Take the quasi-inverse on the actual addition map of the same complement. -/
theorem d11ProductAnnihilator23 (P : AbelianVariety ℚ)
    (desc : d11ClosedDescent P) (flat : P.MilneFiniteFlat)
    (complement : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k)
        (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
        ((q ≫ i) * (t ≫ k)) ≫ u = W.multiplication n) :
    rationalAnnihilators P (AlgebraicClosure ℚ) :=
  d11_product_annihilators P desc (d11ProductFromAddition23 P complement) flat

#print axioms d11ProductAnnihilator23
end Q484.Rank
