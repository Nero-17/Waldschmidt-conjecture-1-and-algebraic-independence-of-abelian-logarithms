import Q484.HeightFull.ActionPolarSource
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]

theorem actionPolarKernelScale (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (inc : schemeTorus K Unit ⟶ T)
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y) :
    let scale := fun (X : Over (Spec (.of K))) (z : X ⟶ schemeTorus K Unit) (y : X ⟶ T) =>
      y * (z ≫ inc)
    (∀ X Y (f : X ⟶ Y) z y, f ≫ scale Y z y = scale X (f ≫ z) (f ≫ y)) ∧
    scale (schemeTorus K Unit) (𝟙 _) 1 = inc ∧
    (∀ X z y, scale X z y ≫ π = y ≫ π) ∧
    (∀ X (y w : X ⟶ T), y ≫ π = w ≫ π → ∃! z, scale X z y = w) ∧
    (∀ X z (y w : X ⟶ T), scale X z (y*w) = y * scale X z w) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f z y
    rw [MonObj.comp_mul, Category.assoc]
  · rw [one_mul, Category.id_comp]
  · intro X z y
    rw [MonObj.mul_comp, Category.assoc, hzero, MonObj.comp_one, mul_one]
  · intro X y w h
    have hh : (y⁻¹ * w) ≫ π = 1 := by
      apply mul_left_cancel (a := y ≫ π)
      rw [← MonObj.mul_comp, mul_inv_cancel_left, mul_one, h]
    obtain ⟨z,hz,hu⟩ := ker X _ hh
    refine ⟨z, by change y * (z ≫ inc) = w; rw [hz, mul_inv_cancel_left], ?_⟩
    intro t ht
    change y * (t ≫ inc) = w at ht
    exact hu t (by rw [← ht, inv_mul_cancel_left])
  · intro X z y w
    exact mul_assoc _ _ _
#print axioms actionPolarKernelScale
end Q484.HeightFull




