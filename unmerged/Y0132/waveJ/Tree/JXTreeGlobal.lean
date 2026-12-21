import JWTreeSections
import JWTreeGamma

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (B : AbelianVariety K) (L : Type)
    [Field L] [Algebra K L]

noncomputable def pointsOver_two_kernel_equiv_global_of_structure
    [IsAffine (pullback (B.multiplication 2).left (0 : B.points).toMul.left)]
    [Algebra K Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤)]
    (hp : pullback.snd (B.multiplication 2).left (0 : B.points).toMul.left =
      (pullback (B.multiplication 2).left (0 : B.points).toMul.left).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap K
          Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤)))) :
    {x : B.pointsOver L // (2 : ℕ) • x = 0} ≃
      (Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤) →ₐ[K] L) :=
  (B.pointsOver_two_kernel_equiv_sections L).trans
    (Q484.Curve.jvGlobalPoints (k := K) (L := L) _ _ hp)

noncomputable def pointsOver_two_kernel_equiv_global
    [IsAffine (pullback (B.multiplication 2).left (0 : B.points).toMul.left)] :
    let p := pullback.snd (B.multiplication 2).left (0 : B.points).toMul.left
    letI := (p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).toAlgebra
    {x : B.pointsOver L // (2 : ℕ) • x = 0} ≃
      (Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤) →ₐ[K] L) :=
  (B.pointsOver_two_kernel_equiv_sections L).trans
    (Q484.Curve.jwGammaPoints (k := K) (L := L)
      (pullback.snd (B.multiplication 2).left (0 : B.points).toMul.left))

end Q484.Geometry.AbelianVariety
