import Q484.Rank.D11DegreeCorollary24

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

/- Q484, line 4160. Milne, Abelian Varieties (1986), Prop. 12.1
   (p. 122) supplies the addition isogeny. Section 8 (p. 115)
   supplies its finite flatness and inverse up to degree. -/
theorem d11MilneIsogenyFromSections25 (P : AbelianVariety ℚ)
    (complement : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left)
    (inverse : ∀ (W : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
      [IsMonHom a], IsFinite a.left → Surjective a.left →
      Flat a.left ∧ ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u),
        ∀ y : P.variety.left, a ≫ u = W.multiplication (a.left.finrank y)) :
    d11MilneIsogeny24 P := by
  intro B i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,ha,hf,hs⟩ := complement B i hcl
  obtain ⟨hflat,u,hu,inv⟩ := @inverse W ((q ≫ i) * (t ≫ k)) ha hf hs
  exact ⟨C,W,q,t,hq,ht,h,k,hk,hf,hflat,hs,u,hu,
    pointSupport P.variety (0 : P.points).toMul,inv _⟩

end Q484.Rank
