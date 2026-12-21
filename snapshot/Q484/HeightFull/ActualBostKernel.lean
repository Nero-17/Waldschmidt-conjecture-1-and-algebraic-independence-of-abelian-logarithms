import Q484.HeightFull.ActualVectorAtlasInput
import Q484.HeightFull.ActualVectorAtlasCubic
import Q484.Geometry.Universal

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] {A : AbelianVariety K}
  {X : Over (Spec (.of K))} (π : X ⟶ A.variety)
  (V : A.variety.left.Opens) (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
  (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π.left)
  (o : Spec (.of K) ⟶ V.toScheme)
  (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)

include ho in
theorem actualBostKernelOrigin (T : Over (Spec (.of K))) :
    (T.hom ≫ o) ≫ V.ι = (1 : T ⟶ A.variety).left := by
  let f : T ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk T.hom (Category.comp_id _)
  rw [Category.assoc, ho]
  exact congrArg (fun g => g.left) (MonObj.comp_one (M := A.variety) f)

include hj ho in
theorem actualBostKernelProjection (T : Over (Spec (.of K))) (z : Γ(T.left,⊤)) :
    (homOfVector (T.hom ≫ o) (fun _ : Unit => z) ≫ j) ≫ π.left =
      (1 : T ⟶ A.variety).left := by
  rw [Category.assoc, ← hj.w, ← Category.assoc, homOfVector_over,
    actualBostKernelOrigin V o ho]

def actualBostKernelPoint (T : Over (Spec (.of K))) (z : Γ(T.left,⊤)) : T ⟶ X :=
  Over.homMk (homOfVector (T.hom ≫ o) (fun _ : Unit => z) ≫ j) (by
    rw [← Over.w π, ← Category.assoc, actualBostKernelProjection π V j hj o ho, Over.w])

theorem actualBostKernelExact (T : Over (Spec (.of K))) (x : T ⟶ X) :
    x ≫ π = 1 ↔ ∃ z : Γ(T.left,⊤), actualBostKernelPoint π V j hj o ho T z = x := by
  constructor
  · intro hx
    have h : (T.hom ≫ o) ≫ V.ι = x.left ≫ π.left :=
      (actualBostKernelOrigin V o ho T).trans (congrArg (fun g => g.left) hx.symm)
    obtain ⟨z,hz⟩ := readChart V π.left j hj (T.hom ≫ o) x.left h
    refine ⟨z,Over.OverMorphism.ext ?_⟩
    change homOfVector (T.hom ≫ o) (fun _ : Unit => z) ≫ j = x.left
    simpa only [Category.id_comp,Scheme.Hom.id_appTop,CommRingCat.id_apply] using hz (𝟙 T.left)
  · rintro ⟨z,rfl⟩
    exact Over.OverMorphism.ext (actualBostKernelProjection π V j hj o ho T z)

theorem actualBostKernelFaithful (T : Over (Spec (.of K))) :
    Function.Injective (actualBostKernelPoint π V j hj o ho T) := by
  intro z w h
  exact coord_eq V j π.left hj (T.hom ≫ o) (congrArg (fun g => g.left) h)

theorem actualBostKernelNatural {T D : Over (Spec (.of K))} (a : D ⟶ T) (z : Γ(T.left,⊤)) :
    a ≫ actualBostKernelPoint π V j hj o ho T z =
      actualBostKernelPoint π V j hj o ho D (a.left.appTop z) := by
  apply Over.OverMorphism.ext
  change a.left ≫ homOfVector (T.hom ≫ o) (fun _ : Unit => z) ≫ j =
    homOfVector (D.hom ≫ o) (fun _ : Unit => a.left.appTop z) ≫ j
  rw [← Category.assoc,pullCoord,← Category.assoc a.left,Over.w]

#print axioms actualBostKernelExact
#print axioms actualBostKernelFaithful
#print axioms actualBostKernelNatural
end
end Q484.HeightFull
