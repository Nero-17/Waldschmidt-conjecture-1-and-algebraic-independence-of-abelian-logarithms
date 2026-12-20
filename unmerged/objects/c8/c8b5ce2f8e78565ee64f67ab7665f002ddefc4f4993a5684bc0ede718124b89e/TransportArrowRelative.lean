import Mathlib

namespace Q484.Crystal
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
set_option maxHeartbeats 2000000

/-- Relative Frobenius when the endomorphism on the base factors through the residue base. -/
noncomputable def transportArrowRelative {S k : C}
    (ι : k ⟶ S) (π : S ⟶ k) (σ : 𝟭 C ⟶ 𝟭 C) (fac : π ≫ ι = σ.app S) :
    𝟭 (Over S) ⟶ Over.pullback ι ⋙ Over.pullback π where
  app X := Over.homMk
    (pullback.lift
      (pullback.lift (σ.app X.left) (X.hom ≫ π) (by
        rw [Category.assoc, fac]
        exact (σ.naturality X.hom).symm))
      X.hom (by simp)) (by simp)
  naturality X Y f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa using σ.naturality f.left
      · simp
    · simp

/-- The absolute power map need only be defined on objects over S. -/
noncomputable def transportArrowRelativeOn {S k : C}
    (ι : k ⟶ S) (π : S ⟶ k) (σ : Over.forget S ⟶ Over.forget S)
    (fac : π ≫ ι = σ.app (Over.mk (𝟙 S))) :
    𝟭 (Over S) ⟶ Over.pullback ι ⋙ Over.pullback π where
  app X := Over.homMk
    (pullback.lift
      (pullback.lift (σ.app X) (X.hom ≫ π) (by
        rw [Category.assoc, fac]
        exact (σ.naturality (Over.homMk X.hom (by simp) : X ⟶ Over.mk (𝟙 S))).symm))
      X.hom (by simp)) (by simp)
  naturality X Y f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa using σ.naturality f
      · simp
    · simp

#print axioms transportArrowRelativeOn
#print axioms transportArrowRelative
end Q484.Crystal


