import Q484.HeightFull.ActionRankLimitBase
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Classical
namespace Q484.HeightFull
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (K : Type) [Field K] [NumberField K]

def actionRankRings : actionRankIndex K ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (actionRankRing i)
  map f := CommRingCat.ofHom (actionRankTransition (leOfHom f))
  map_id i := by
    ext x
    exact DFunLike.congr_fun (actionRankTransition_id i) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (actionRankTransition_comp (leOfHom f) (leOfHom g)).symm x

def actionRankCocone : Cocone (actionRankRings K) where
  pt := CommRingCat.of K
  ι :=
    { app := fun i => CommRingCat.ofHom (actionRankIn i)
      naturality := by
        intro i j f
        ext x
        exact actionRankIn_transition_apply (leOfHom f) x }

def actionRankColimit : IsColimit (actionRankCocone K) := by
  apply isColimitOfReflects (forget CommRingCat)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change K at x
    obtain ⟨i,y,h⟩ := (actionRankEventualRep x).exists
    exact ⟨i,y,h.symm⟩
  · intro i x y h
    have he : x = y := actionRankIn_injective i h
    exact ⟨i, 𝟙 i, by rw [he]⟩

def actionRankDiagram := (actionRankRings K).op ⋙ Scheme.Spec

def actionRankCone : Cone (actionRankDiagram K) :=
  Scheme.Spec.mapCone (coneOfCoconeUnop (F := (actionRankRings K).op) (actionRankCocone K))

def actionRankLimit : IsLimit (actionRankCone K) :=
  isLimitOfPreserves Scheme.Spec
    (isLimitConeOfCoconeUnop (actionRankRings K).op (actionRankColimit K))

#print axioms actionRankColimit
#print axioms actionRankLimit
end
end Q484.HeightFull
