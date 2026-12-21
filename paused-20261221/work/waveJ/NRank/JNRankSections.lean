import Q484.Refs25.IsogenyDegree

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000

/-- Both complementary projections use the same inverse and the same degree. -/
theorem jointComplementSections (P B : AbelianVariety ℚ)
    (s : MilneDegreeSections25 P) (i : B.variety ⟶ P.variety)
    [IsMonHom i] (hi : IsClosedImmersion i.left) :
    ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
      (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
      (_h : IsLimit (BinaryFan.mk q t))
      (k : C.variety ⟶ P.variety) (_hk : IsMonHom k)
      (b : P.variety ⟶ B.variety) (c : P.variety ⟶ C.variety),
      let a := (q ≫ i) * (t ≫ k)
      IsMonHom b ∧ IsMonHom c ∧ IsFinite a.left ∧ Surjective a.left ∧ Flat a.left ∧
        ∀ y : P.variety.left,
          a ≫ b = W.multiplication (a.left.finrank y) ≫ q ∧
          a ≫ c = W.multiplication (a.left.finrank y) ≫ t := by
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,ha,hf,hs⟩ := s.complement B i hi
  let a := (q ≫ i) * (t ≫ k)
  letI : IsMonHom a := ha
  obtain ⟨flat,u,hu,inv⟩ := (d11MilneSectionsOfDegree25 P s).inverse W a hf hs
  refine ⟨C,W,q,t,hq,ht,h,k,hk,u ≫ q,u ≫ t,?_,?_,hf,hs,flat,?_⟩
  · infer_instance
  · infer_instance
  intro y
  change a ≫ u ≫ q = _ ∧ a ≫ u ≫ t = _
  exact ⟨(Category.assoc a u q).symm.trans (congrArg (fun f => f ≫ q) (inv y)),
    (Category.assoc a u t).symm.trans (congrArg (fun f => f ≫ t) (inv y))⟩

end Q484.Rank
