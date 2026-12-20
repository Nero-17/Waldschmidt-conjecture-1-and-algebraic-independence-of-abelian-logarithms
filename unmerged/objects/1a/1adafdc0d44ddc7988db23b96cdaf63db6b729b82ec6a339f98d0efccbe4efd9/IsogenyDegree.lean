import Q484.Main.SourceIntroduction25
import Q484.Refs25.FlatRank

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Milne, Abelian Varieties (1986), pp. 115, 122. The order of the
kernel is the rank of the finite flat map over the identity. -/
structure MilneDegreeSections25 (P : AbelianVariety ℚ) : Prop where
  complement : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left
  inverse : ∀ (W : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
      [IsMonHom a], IsFinite a.left → Surjective a.left →
      Flat a.left ∧ ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u),
        a ≫ u = W.multiplication
          (a.left.finrank (pointSupport P.variety (0 : P.points).toMul))

theorem d11MilneSectionsOfDegree25 (P : AbelianVariety ℚ)
    (s : MilneDegreeSections25 P) : Q484.Main.MilneSections25 P where
  complement := s.complement
  inverse := by
    intro W a ha hf hs
    obtain ⟨ht,u,hu,inv⟩ := s.inverse W a hf hs
    refine ⟨ht,u,hu,?_⟩
    intro y
    rw [d11FlatRank25 W P a hf ht y (pointSupport P.variety (0 : P.points).toMul)]
    exact inv

end Q484.Rank
