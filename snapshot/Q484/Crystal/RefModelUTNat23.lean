import Q484.Crystal.LocalReference23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'

theorem refModelUTNat23 {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup R] [Module K R]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S : M} {Y : C} (m : red.obj S ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] R)
    (f : S ⟶ S) (c : Y ⟶ Y) (square : m.hom ≫ c = red.map f ≫ m.hom)
    (q : Module.End K R)
    (read : ∀ z, a ((dR.map f.op).hom z) = q (a z)) (x : H) :
    localReference23 red crys dR compare m yc a (specialN7Read crys yc yc c x) =
      q (localReference23 red crys dR compare m yc a x) := by
  obtain ⟨w,rfl⟩ := yc.surjective x
  have h := congrArg (fun t : red.obj S ⟶ Y => (crys.map t.op).hom w) square
  simp only [op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have n : crys.map (red.map f).op ≫ compare.hom.app (Opposite.op S) =
      compare.hom.app (Opposite.op S) ≫ dR.map f.op :=
    compare.hom.naturality f.op
  have hn := congrArg (fun t : crys.obj (Opposite.op (red.obj S)) ⟶
      dR.obj (Opposite.op S) => t.hom ((crys.map m.hom.op).hom w)) n
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  simp only [localReference23, specialN7Read, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, specialN7ComparisonApply]
  rw [h, hn, read]

#print axioms refModelUTNat23
end Q484.Crystal.NeroFirstCopy
