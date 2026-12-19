import Q484.HeightFull.ActualBostKernelFactor
import Q484.HeightFull.ActualBostKernelAdd

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
variable {K : Type} [Field K] {A : AbelianVariety K} {X : Over (Spec (.of K))}
  (π : X ⟶ A.variety) {V : A.variety.left.Opens}
  {j : 𝔸(Unit; V.toScheme) ⟶ X.left}
  (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π.left)
  (o : Spec (.of K) ⟶ V.toScheme)
  (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
local notation "κ" => actualBostKernelPoint π V j hj o ho
local notation "β" => (lift (fst X X ≫ π) (snd X X ≫ π))
local notation "Z" => (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)

theorem actualBostKernelOriginPair (O : (A.variety ⊗ A.variety).left.Opens)
    (B : (X ⊗ X).left.Opens) (eq : B = (β).left ⁻¹ᵁ O)
    (g : B.toScheme ⟶ O.toScheme) (hg : g ≫ O.ι = B.ι ≫ (β).left)
    (r : Γ(O.toScheme,⊤)) (p : Spec (.of K) ⟶ O.toScheme)
    (hp : p ≫ O.ι = (lift Z Z).left) (zero : p.appTop r = 0)
    (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)) :
    ∃ a : T.left ⟶ B.toScheme, a ≫ B.ι = (lift (κ T z) (κ T w)).left ∧
      a.appTop (g.appTop r) = 0 := by
  let t : T ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk T.hom (Category.comp_id _)
  have proj (x : Γ(T.left,⊤)) : κ T x ≫ π = 1 :=
    Over.OverMorphism.ext (actualBostKernelProjection π V j hj o ho T x)
  have e : lift (κ T z) (κ T w) ≫ β = t ≫ lift Z Z := by
    ext <;> simp only [Category.assoc,lift_fst,lift_snd,MonObj.comp_one]
    · rw [← Category.assoc,lift_fst,proj]
    · rw [← Category.assoc,lift_snd,proj]
  apply actualBostKernelFactor (β).left O B eq g hg r p zero _ T.hom
  rw [hp]
  exact congrArg (fun d => d.left) e

#print axioms actualBostKernelOriginPair
end Q484.HeightFull
