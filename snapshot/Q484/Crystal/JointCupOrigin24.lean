import Q484.Crystal.LocalReference23
import Q484.Crystal.ExceptionNeroCupCMRead23

open CategoryTheory IsLocalRing Module
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 5000000

theorem jointCupOrigin24
    {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R]

    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dr : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dr)
    (cc : ∀ X : C, crys.obj (Opposite.op X) →ₗ[K] crys.obj (Opposite.op X) →ₗ[K] K)
    (dc : ∀ S : M, dr.obj (Opposite.op S) →ₗ[K] dr.obj (Opposite.op S) →ₗ[K] K)
    (isoCup : ∀ {X Y : C} (m : X ≅ Y) z w,
      cc X ((crys.map m.hom.op).hom z) ((crys.map m.hom.op).hom w) = cc Y z w)
    (compareCup : ∀ S : M, ∀ z w,
      dc S ((compare.hom.app (Opposite.op S)).hom z)
        ((compare.hom.app (Opposite.op S)).hom w) = cc (red.obj S) z w)
    {Y : C} (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    {S : M} (m : red.obj S ≅ Y) (a : dr.obj (Opposite.op S) ≃ₗ[K] R)
    (e : (K × K) ≃ₗ[K] R)
    (norm : dc S (a.symm (e (1,0))) (a.symm (e (0,1))) = 1) :
    let g := e.trans (localReference23 red crys dr compare m yc a).symm
    cc Y (yc.symm (g (1,0))) (yc.symm (g (0,1))) = 1 := by
  intro g
  have h (v : K × K) :
      (compare.hom.app (Opposite.op S)).hom
        ((crys.map m.hom.op).hom (yc.symm (g v))) = a.symm (e v) := by
    apply a.injective
    rw [LinearEquiv.apply_symm_apply, ← specialN7ComparisonApply red crys dr compare m yc a,
      LinearEquiv.apply_symm_apply]
    exact (localReference23 red crys dr compare m yc a).apply_symm_apply _
  rw [← isoCup m, ← compareCup, h, h]
  exact norm

#print axioms jointCupOrigin24
end Q484.Crystal.NeroFirstCopy
