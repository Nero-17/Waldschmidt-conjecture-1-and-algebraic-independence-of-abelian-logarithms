import JActualMilnePowerGroupIso
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneTransportComplement {P Q : AbelianVariety ℚ}
    (s : MilneDegreeSections25 P) (e : P.variety ≅ Q.variety)
    [IsMonHom e.hom] [IsMonHom e.inv] :
    ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ Q.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ Q.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left := by
  intro B i hiMon hi
  have hi' : IsClosedImmersion (i ≫ e.inv).left := by
    change IsClosedImmersion (i.left ≫ e.inv.left)
    infer_instance
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,ha,hf,hs⟩ := s.complement B (i ≫ e.inv) hi'
  let a := (q ≫ i ≫ e.inv) * (t ≫ k)
  have heq : a ≫ e.hom = (q ≫ i) * (t ≫ k ≫ e.hom) := by
    dsimp only [a]
    rw [MonObj.mul_comp]
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  haveI : IsFinite a.left := hf
  haveI : Surjective a.left := hs
  haveI : IsMonHom a := ha
  refine ⟨C,W,q,t,hq,ht,h,k ≫ e.hom,inferInstance,?_⟩
  dsimp only
  rw [← heq]
  refine ⟨inferInstance,?_,?_⟩
  · change IsFinite (a.left ≫ e.hom.left)
    infer_instance
  · change Surjective (a.left ≫ e.hom.left)
    infer_instance

end Q484.Main
