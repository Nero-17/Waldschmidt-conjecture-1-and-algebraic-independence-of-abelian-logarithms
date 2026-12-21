import Q484.Refs25.Torsion
import Q484.Refs25.IsogenyDegree

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Restrict the inverse of the addition isogeny to both factors. -/
theorem milneBothInclusions25 (P B : AbelianVariety ℚ)
    (s : MilneDegreeSections25 P) (i : B.variety ⟶ P.variety)
    [IsMonHom i] (hi : IsClosedImmersion i.left) :
    ∃ (C W : AbelianVariety ℚ) (k : C.variety ⟶ P.variety) (j : B.variety ⟶ W.variety)
      (l : C.variety ⟶ W.variety) (a : W.variety ⟶ P.variety)
      (u : P.variety ⟶ W.variety),
      j ≫ a = i ∧ l ≫ a = k ∧ IsFinite a.left ∧ Surjective a.left ∧
      Flat a.left ∧ IsMonHom u ∧ ∀ y : P.variety.left,
        i ≫ u = j ≫ W.multiplication (a.left.finrank y) ∧
        k ≫ u = l ≫ W.multiplication (a.left.finrank y) := by
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,ha,hf,hs⟩ := s.complement B i hi
  let a := (q ≫ i) * (t ≫ k)
  letI : IsMonHom a := ha
  obtain ⟨flat,u,hu,inv⟩ := (d11MilneSectionsOfDegree25 P s).inverse W a hf hs
  let j := h.lift (BinaryFan.mk (𝟙 B.variety) (1 : B.variety ⟶ C.variety))
  have jq : j ≫ q = 𝟙 _ := h.fac (BinaryFan.mk (𝟙 B.variety) (1 : B.variety ⟶ C.variety)) ⟨WalkingPair.left⟩
  have jt : j ≫ t = 1 := h.fac (BinaryFan.mk (𝟙 B.variety) (1 : B.variety ⟶ C.variety)) ⟨WalkingPair.right⟩
  have ji : j ≫ a = i := by
    dsimp only [a]
    rw [MonObj.comp_mul, ← Category.assoc, jq, Category.id_comp,
      ← Category.assoc, jt] <;> simp
  let l := h.lift (BinaryFan.mk (1 : C.variety ⟶ B.variety) (𝟙 C.variety))
  have lq : l ≫ q = 1 := h.fac (BinaryFan.mk (1 : C.variety ⟶ B.variety) (𝟙 C.variety)) ⟨WalkingPair.left⟩
  have lt : l ≫ t = 𝟙 _ := h.fac (BinaryFan.mk (1 : C.variety ⟶ B.variety) (𝟙 C.variety)) ⟨WalkingPair.right⟩
  have lk : l ≫ a = k := by
    dsimp only [a]
    rw [MonObj.comp_mul, ← Category.assoc, lq, ← Category.assoc, lt, Category.id_comp] <;> simp
  refine ⟨C,W,k,j,l,a,u,ji,lk,hf,hs,flat,hu,?_⟩
  intro y
  constructor
  · rw [← inv y, ← Category.assoc, ji]
  · rw [← inv y, ← Category.assoc, lk]
end Q484.Rank
