import Q484.Crystal.RefModel00Cup
import Q484.Crystal.ExceptionNeroCupNatLayer23

open CategoryTheory IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 5000000
theorem cupRefIntegral23
    {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H R T L : Type} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup R] [Module K R] [AddCommGroup T] [Module K T]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3] (lift : L →+* K)
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ S : M} {Y : C} (m₀ : red.obj S₀ ≅ Y) (m : red.obj S ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K] R)
    (a : dR.obj (Opposite.op S) ≃ₗ[K] T)
    (f : S₀ ⟶ S) (hf : red.map f ≫ m.hom = m₀.hom)
    (x : H ≃ₗ[K] T) (dest : x = specialN7Comparison red crys dR compare m yc a)
    (b : (K × K) ≃ₗ[K] R)
    (cup : T →ₗ[K] T →ₗ[K] K)
    (coord : dR.obj (Opposite.op S₀) →ₗ[K] (K × K))
    (pull : ∀ u v, cup (a u) (a v) =
      (coord ((dR.map f.op).hom u)).1 * (coord ((dR.map f.op).hom v)).2 -
      (coord ((dR.map f.op).hom u)).2 * (coord ((dR.map f.op).hom v)).1)
    (A : Matrix (Fin 2) (Fin 2) BV)
    (one : coord (a₀.symm (b (1,0))) = (lift (A 0 0 : L), lift (A 1 0 : L)))
    (two : coord (a₀.symm (b (0,1))) = (lift (A 0 1 : L), lift (A 1 1 : L)))
    (layers : ∀ n : ℕ, let q := algebraMap BV (firstCMLevelRing BV n);
      CupLayerColumns23 (q (A 0 0),q (A 1 0)) (q (A 0 1),q (A 1 1))) :
    let g := b.trans (localReference23 red crys dR compare m₀ yc a₀).symm
    cup (x (g (1,0))) (x (g (0,1))) = 1 := by
  intro g
  have back (z : K × K) :
      (dR.map f.op).hom (a.symm (x (g z))) = a₀.symm (b z) := by
    apply a₀.injective
    rw [LinearEquiv.apply_symm_apply]
    exact refModel00Dest red crys dR compare m₀ m yc a₀ a f hf x dest (b z)
  have h := pull (a.symm (x (g (1,0)))) (a.symm (x (g (0,1))))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, back, back, one, two] at h
  have hd := congrArg (lift.comp BV.toSubring.subtype) (cupNatLayer23 BV A layers)
  rw [map_sub, map_mul, map_mul, map_one] at hd
  exact h.trans hd

#print axioms cupRefIntegral23
end Q484.Crystal.NeroFirstCopy
