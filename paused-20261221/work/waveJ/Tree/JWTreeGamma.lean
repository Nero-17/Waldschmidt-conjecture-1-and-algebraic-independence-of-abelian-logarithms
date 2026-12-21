import JVTreeSpec

open CategoryTheory AlgebraicGeometry

namespace Q484.Curve

universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {X : Scheme.{u}} [IsAffine X]

theorem jwGammaStructure (p : X ⟶ Spec (CommRingCat.of k)) :
    letI := (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
    p = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, ⊤))) := by
  change p = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp

noncomputable def jwGammaPoints (p : X ⟶ Spec (CommRingCat.of k)) :
    letI := (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
    {f : Spec (CommRingCat.of L) ⟶ X //
      f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (Γ(X, ⊤) →ₐ[k] L) := by
  letI := (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  exact jvGlobalPoints (L := L) X p (jwGammaStructure p)

end Q484.Curve
