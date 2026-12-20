import Q484.HeightFull.ActionRankColimit

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped Classical
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)

def descendTailRings : actionRankIndex K ⥤ CommRingCat.{0} where
  obj d := CommRingCat.of (actionRankRing (i ⊔ d))
  map f := CommRingCat.ofHom (actionRankTransition (sup_le_sup (le_refl i) (leOfHom f)))
  map_id d := by
    ext x
    exact DFunLike.congr_fun (actionRankTransition_id (i ⊔ d)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (actionRankTransition_comp
      (sup_le_sup (le_refl i) (leOfHom f)) (sup_le_sup (le_refl i) (leOfHom g))).symm x

def descendTailCocone : Cocone (descendTailRings i) where
  pt := CommRingCat.of K
  ι :=
    { app := fun d => CommRingCat.ofHom (actionRankIn (i ⊔ d))
      naturality := by
        intro d e f
        ext x
        exact actionRankIn_transition_apply (sup_le_sup (le_refl i) (leOfHom f)) x }

def descendTailColimit : IsColimit (descendTailCocone i) := by
  apply isColimitOfReflects (forget CommRingCat)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change K at x
    obtain ⟨d,y,h⟩ := (actionRankEventualRep x).exists
    have hd : d ≤ i ⊔ d := le_sup_right
    exact ⟨d,actionRankTransition hd y, (h.symm.trans (actionRankIn_transition_apply hd y).symm)⟩
  · intro d x y h
    have he : x = y := actionRankIn_injective (i ⊔ d) h
    exact ⟨d, 𝟙 d, by rw [he]⟩

def descendTailDiagram := (descendTailRings i).op ⋙ Scheme.Spec

def descendTailCone : Cone (descendTailDiagram i) :=
  Scheme.Spec.mapCone (coneOfCoconeUnop (F := (descendTailRings i).op) (descendTailCocone i))

def descendTailLimit : IsLimit (descendTailCone i) :=
  isLimitOfPreserves Scheme.Spec
    (isLimitConeOfCoconeUnop (descendTailRings i).op (descendTailColimit i))

def descendTailBase := Spec.map (CommRingCat.ofHom (actionRankIn i))

def descendTailStructure :
    descendTailDiagram i ⟶ (Functor.const _).obj (Spec (.of (actionRankRing i))) where
  app d := Spec.map (CommRingCat.ofHom
    (actionRankTransition (show i ≤ i ⊔ d.unop from le_sup_left)))
  naturality d e f := by
    change Spec.map ((descendTailRings i).map f.unop) ≫
      Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ e.unop from le_sup_left))) =
      Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ d.unop from le_sup_left))) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact DFunLike.congr_fun (actionRankTransition_comp
      (show i ≤ i ⊔ e.unop from le_sup_left)
      (sup_le_sup (le_refl i) (leOfHom f.unop))) x

theorem descendTailCompatible (d : (actionRankIndex K)ᵒᵖ) :
    (descendTailCone i).π.app d ≫ (descendTailStructure i).app d = descendTailBase i := by
  change Spec.map (CommRingCat.ofHom (actionRankIn (i ⊔ d.unop))) ≫
    Spec.map (CommRingCat.ofHom (actionRankTransition (show i ≤ i ⊔ d.unop from le_sup_left))) =
    Spec.map (CommRingCat.ofHom (actionRankIn i))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact actionRankIn_transition_apply (show i ≤ i ⊔ d.unop from le_sup_left) x

theorem descendTailAffine (d : (actionRankIndex K)ᵒᵖ) :
    IsAffine ((descendTailDiagram i).obj d) := by
  change IsAffine (Spec ((descendTailRings i).obj d.unop))
  infer_instance

#print axioms descendTailLimit
#print axioms descendTailCompatible
end
end Q484.HeightFull

