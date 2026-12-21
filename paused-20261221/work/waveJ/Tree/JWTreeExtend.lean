import Mathlib
namespace Q484.Curve
variable {k R F C : Type*} [CommRing k] [CommRing R] [Field F] [Field C]
  [Algebra k R] [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
theorem pointExtension_injective (i : F →ₐ[k] C) :
    Function.Injective (fun g : R →ₐ[k] F => i.comp g) := by
  intro g h e
  apply AlgHom.ext
  intro x
  apply i.injective
  exact DFunLike.congr_fun e x

theorem pointDescent_existsUnique (f : R →ₐ[k] C)
    (hf : ∀ x, ∃ y : F, algebraMap F C y = f x) :
    ∃! g : R →ₐ[k] F, (IsScalarTower.toAlgHom k F C).comp g = f := by
  choose lift hlift using hf
  have hinj := (algebraMap F C).injective
  let g : R →ₐ[k] F :=
    { toFun := lift
      map_zero' := hinj (by rw [hlift, map_zero, map_zero])
      map_one' := hinj (by rw [hlift, map_one, map_one])
      map_add' := fun x y => hinj (by rw [hlift, map_add, map_add, hlift, hlift])
      map_mul' := fun x y => hinj (by rw [hlift, map_mul, map_mul, hlift, hlift])
      commutes' := fun x => hinj (by rw [hlift, f.commutes, IsScalarTower.algebraMap_apply k F C x]) }
  have hg : (IsScalarTower.toAlgHom k F C).comp g = f := by
    apply AlgHom.ext
    intro x
    exact hlift x
  refine ⟨g, hg, ?_⟩
  intro h hh
  exact pointExtension_injective (R := R) (IsScalarTower.toAlgHom k F C) (hh.trans hg.symm)

noncomputable def pointDescent (f : R →ₐ[k] C)
    (hf : ∀ x, ∃ y : F, algebraMap F C y = f x) : R →ₐ[k] F :=
  Classical.choose (pointDescent_existsUnique f hf).exists

theorem pointDescent_comp (f : R →ₐ[k] C)
    (hf : ∀ x, ∃ y : F, algebraMap F C y = f x) :
    (IsScalarTower.toAlgHom k F C).comp (pointDescent f hf) = f :=
  Classical.choose_spec (pointDescent_existsUnique f hf).exists
theorem pointDescent_extension (g : R →ₐ[k] F) :
    pointDescent (F := F) ((IsScalarTower.toAlgHom k F C).comp g)
      (fun x => ⟨g x, rfl⟩) = g := by
  apply pointExtension_injective (R := R) (IsScalarTower.toAlgHom k F C)
  exact pointDescent_comp (F := F) ((IsScalarTower.toAlgHom k F C).comp g)
    (fun x => ⟨g x, rfl⟩)

end Q484.Curve

