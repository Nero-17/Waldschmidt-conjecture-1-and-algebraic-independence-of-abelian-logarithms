import Q484.Refs25.Isogeny
import Q484.Refs25.IsogenyDegree

namespace Q484.Rank
open Q484.Geometry Q484.Main CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Milne, Abelian Varieties (1986), Prop. 12.1, p. 122 and §8, p. 115.
The same inverse is specialized at the identity of the chosen power. -/
theorem actualMilneDegreeFromReferences (P : AbelianVariety ℚ)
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
    MilneDegreeSections25 P where
  complement := complement
  inverse := by
    intro W a ha hf hs
    obtain ⟨ht,u,hu,hinv⟩ := @inverse W a ha hf hs
    exact ⟨ht,u,hu,hinv (pointSupport P.variety (0 : P.points).toMul)⟩

theorem actualMilneDegreeIffSections (P : AbelianVariety ℚ) :
    MilneDegreeSections25 P ↔ MilneSections25 P := by
  exact ⟨d11MilneSectionsOfDegree25 P,
    fun s => actualMilneDegreeFromReferences P s.complement s.inverse⟩

theorem actualMilneDegreeAddition (P : AbelianVariety ℚ)
    (s : MilneDegreeSections25 P) : d11MilneIsogeny24 P := by
  exact d11MilneIsogenyFromSections25 P s.complement
    (d11MilneSectionsOfDegree25 P s).inverse

end Q484.Rank
