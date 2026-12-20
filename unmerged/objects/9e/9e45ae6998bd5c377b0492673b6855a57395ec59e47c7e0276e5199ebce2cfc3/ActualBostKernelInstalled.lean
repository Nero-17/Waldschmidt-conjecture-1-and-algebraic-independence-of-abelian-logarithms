import Q484.HeightFull.ActualBostKernelPull
import Q484.HeightFull.ActualBostKernelExtension
import Q484.HeightFull.ActualVectorAtlasGroupOver

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {X : Scheme.{0}} (π : X ⟶ A.variety.left)
    {U V : A.variety.left.Opens}
    {i : 𝔸(Unit; U.toScheme) ⟶ X} {j : 𝔸(Unit; V.toScheme) ⟶ X}
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (o : Spec (.of K) ⟶ V.toScheme)
    (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)

include hj ho in
theorem actualBostKernelInstalled
    (O : (Limits.pullback A.variety.hom A.variety.hom).Opens)
    (c : BaseCorrection U V A.variety.hom O)
    (f g q : O.toScheme ⟶ V.toScheme)
    (first : c.first = .inr f) (second : c.secondInput = .inr g)
    (hf : f ≫ V.ι = O.ι ≫ (Limits.pullback.fst A.variety.hom A.variety.hom))
    (p : Spec (.of K) ⟶ O.toScheme)
    (hp : p ≫ O.ι = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left)
    (atZero : ∀ t : Spec (.of K) ⟶ O.toScheme, t ≫ f = o → t.appTop c.value = 0) :
    let Y := Over.mk (π ≫ A.variety.hom)
    ∀ (proj : Y ⟶ A.variety), proj.left = π →
    let L := (pairBase π A.variety.hom) ⁻¹ᵁ O
    ∀ (m : Y ⊗ Y ⟶ Y), m ≫ proj = (fst Y Y ≫ proj) * (snd Y Y ≫ proj) →
    let a := IsOpenImmersion.lift O.ι (L.ι ≫ pairBase π A.variety.hom)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
    (∃ z, Computes i j (pullCorrection π A.variety.hom (L := L) c a
      (IsOpenImmersion.lift_fac _ _ _)) z ∧
      L.ι ≫ m.left = homOfVector (a ≫ q) (fun _ : Unit => z) ≫ j) →
    ∀ [GrpObj Y] [IsCommMonObj Y] [IsMonHom proj] [LocallyOfFiniteType Y.hom]
      [QuasiCompact Y.hom] [IsSeparated Y.hom] [Smooth proj.left] [Surjective proj.left],
    (∀ (T : Over (Spec (.of K))) (x y : T ⟶ Y), x * y = plus m x y) →
    ∃ E : VectorExtension A, E.total = Y ∧ E.degree = 1 ∧ HEq E.projection proj := by
  intro Y proj hp₁ L m base a H group comm mon lf qc sep sm sur mul
  have hp₂ : proj = (Over.homMk π rfl : Y ⟶ A.variety) := Over.OverMorphism.ext hp₁
  subst proj
  have add := actualBostKernelPull (A:=A) (i:=i) (j:=j) π hj o ho O c f g q first second hf p hp
    atZero m base a (IsOpenImmersion.lift_fac _ _ _) H
  let E := actualBostKernelExtension (A:=A) (X:=Y) (Over.homMk π rfl) V j hj o ho
    (fun T x y => (add T x y).trans (mul T _ _).symm)
  exact ⟨E,rfl,rfl,HEq.rfl⟩

#print axioms actualBostKernelInstalled
end Q484.HeightFull


