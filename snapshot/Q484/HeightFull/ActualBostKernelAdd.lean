import Q484.HeightFull.ActualBostKernelPatch
import Q484.HeightFull.ActualVectorAtlasGroup

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory
open Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
variable {K : Type} [Field K] {A : AbelianVariety K} {X : Over (Spec (.of K))}
  (π : X ⟶ A.variety) {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ X.left} {j : 𝔸(Unit; V.toScheme) ⟶ X.left}
  (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π.left)
  (o : Spec (.of K) ⟶ V.toScheme)
  (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
local notation "κ" => actualBostKernelPoint π V j hj o ho

theorem actualBostKernelAdd (m : X ⊗ X ⟶ X)
    (base : m ≫ π = (fst X X ≫ π) * (snd X X ≫ π))
    {B : (X ⊗ X).left.Opens}
    (c : Correction U V π.left (fst X X).left (snd X X).left B)
    (r : Γ(B.toScheme,⊤)) (comp : Computes i j c r)
    (u v q : B.toScheme ⟶ V.toScheme)
    (hu : c.first = .inr u) (hv : c.secondInput = .inr v)
    (out : B.ι ≫ m.left = homOfVector q (fun _ : Unit => r) ≫ j)
    (factor : ∀ (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)),
      ∃ a : T.left ⟶ B.toScheme, a ≫ B.ι = (lift (κ T z) (κ T w)).left ∧
        a.appTop c.value = 0) (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)) :
    κ T (z+w) = plus m (κ T z) (κ T w) := by
  obtain ⟨a,ha,hzero⟩ := factor T z w
  have proj (x : Γ(T.left,⊤)) : κ T x ≫ π = 1 :=
    Over.OverMorphism.ext (actualBostKernelProjection π V j hj o ho T x)
  have h : plus m (κ T z) (κ T w) ≫ π = 1 := by
    rw [plus,Category.assoc,base,MonObj.comp_mul,← Category.assoc,
      ← Category.assoc (lift _ _) (snd _ _),lift_fst,lift_snd,proj,proj,one_mul]
  apply Over.OverMorphism.ext
  symm
  change (lift (κ T z) (κ T w)).left ≫ m.left = _
  rw [← ha,Category.assoc]
  refine actualBostKernelPatch hj c r comp u v q hu hv out a (T.hom ≫ o) z w ?_ ?_ ?_ hzero
  · rw [← Category.assoc,ha]
    exact congrArg (fun d => d.left) (lift_fst (κ T z) (κ T w))
  · rw [← Category.assoc,ha]
    exact congrArg (fun d => d.left) (lift_snd (κ T z) (κ T w))
  · rw [← Category.assoc,ha,actualBostKernelOrigin V o ho]
    exact congrArg (fun d => d.left) h

#print axioms actualBostKernelAdd
end Q484.HeightFull
