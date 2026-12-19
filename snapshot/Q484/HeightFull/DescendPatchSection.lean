import Q484.HeightFull.DescendActualFiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The unit of the integral split torus gives sections on all the descended patches. -/
theorem descendPatchSection (J : Type) [Finite J] {R : Type} [CommRing R]
    {D Z X : Scheme.{0}} (s : D ⟶ Z) (a : Z ⟶ Spec (.of R)) (proj : X ⟶ D)
    {n : ℕ} (V : Fin n → Z.Opens)
    (charts : let p := pullback.fst (s ≫ a) (schemeTorus R J).hom
              ∀ j, ∃ chart : (descendPatch p (fun k => s ⁻¹ᵁ V k) j).toScheme ⟶ X,
                IsPullback (p ∣_ (s ⁻¹ᵁ V j)) chart (s ⁻¹ᵁ V j).ι proj) :
    ∃ lift : ∀ j, (s ⁻¹ᵁ V j).toScheme ⟶ X, ∀ j, lift j ≫ proj = (s ⁻¹ᵁ V j).ι := by
  refine Classical.axiomOfChoice (β := fun j : Fin n => (s ⁻¹ᵁ V j).toScheme ⟶ X)
    (r := fun j t => t ≫ proj = (s ⁻¹ᵁ V j).ι) ?_
  intro j
  let U := s ⁻¹ᵁ V j
  let p := pullback.fst (s ≫ a) (schemeTorus R J).hom
  let unit : Over.mk (U.ι ≫ s ≫ a) ⟶ schemeTorus R J :=
    lineBase _ ≫ unitSections R J 0
  have square := (isPullback_morphismRestrict p U).paste_vert
    (IsPullback.of_hasPullback (s ≫ a) (schemeTorus R J).hom)
  have eq : 𝟙 U.toScheme ≫ U.ι ≫ s ≫ a = unit.left ≫ (schemeTorus R J).hom := by
    rw [Category.id_comp, Over.w]
    rfl
  obtain ⟨chart, hc⟩ := charts j
  refine ⟨square.lift _ _ eq ≫ chart, ?_⟩
  rw [Category.assoc, ← hc.w, ← Category.assoc, square.lift_fst, Category.id_comp]

#print axioms descendPatchSection
end Q484.HeightFull
