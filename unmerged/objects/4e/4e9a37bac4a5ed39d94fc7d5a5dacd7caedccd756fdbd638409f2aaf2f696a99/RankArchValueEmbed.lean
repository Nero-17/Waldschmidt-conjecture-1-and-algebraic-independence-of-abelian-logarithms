import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitChartKernel
import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T B : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : C)
    (π : T ⟶ B) [IsMonHom π]
    (κ : ((mapFieldPoints (L:=ℂ) π)).ker ≃+ Additive ℂˣ)
    (s : schemePoints B (Over.mk (fieldSpecMap K ℂ)) → schemePoints T (Over.mk (fieldSpecMap K ℂ))) (hs : ∀ a : schemePoints B (Over.mk (fieldSpecMap K ℂ)), (mapFieldPoints (L:=ℂ) π) (s a) = a)
    (φ : schemePoints B (Over.mk (fieldSpecMap K ℂ)) →+ C)
    (hμ : ∀ a b : schemePoints B (Over.mk (fieldSpecMap K ℂ)), κ ⟨s a + s b - s (a+b), by
      change (mapFieldPoints (L:=ℂ) π) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)

include hμ in
noncomputable def rankArchValueEmbed : schemePoints T (Over.mk (fieldSpecMap K L)) →+ D.Point q :=
  (D.sectionLift q (mapFieldPoints (L:=ℂ) π) κ s hs φ hμ).comp (restrictPoints T (fieldTowerArrow K L ℂ))

theorem rankArchValueEmbed_base (y : schemePoints T (Over.mk (fieldSpecMap K L))) :
    D.projection q (rankArchValueEmbed D q π κ s hs φ hμ y) =
      φ (restrictPoints B (fieldTowerArrow K L ℂ) (mapFieldPoints π y)) := by
  rw [rankArchValueEmbed,AddMonoidHom.comp_apply]
  change (D.sectionLift q (mapFieldPoints (L:=ℂ) π) κ s hs φ hμ _).base = _
  rw [D.sectionLift_base]
  exact congrArg φ (congrArg Additive.ofMul (Category.assoc (fieldTowerArrow K L ℂ) y.toMul π))

variable (inc : schemeTorus K Unit ⟶ T)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
include hi in
theorem rankArchValueEmbed_kernel (m : Additive Lˣ) :
    rankArchValueEmbed D q π κ s hs φ hμ
      (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ inc)) =
      ⟨0, Additive.ofMul (Units.map (algebraMap L ℂ).toMonoidHom m.toMul)⟩ := by
  let a := Additive.ofMul (Units.map (algebraMap L ℂ).toMonoidHom m.toMul)
  have e : restrictPoints T (fieldTowerArrow K L ℂ)
      (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ inc)) = (κ.symm a).val := by
    apply Additive.toMul.injective
    change fieldTowerArrow K L ℂ ≫ unitPoint K L Unit (fun _ => m) ≫ inc = _
    rw [← Category.assoc,markedUnitTower,hi]
  rw [rankArchValueEmbed,AddMonoidHom.comp_apply,e,D.sectionLift_kernel,κ.apply_symm_apply]

include hi hμ in
theorem rankArchValueEmbed_ker (inj : Function.Injective φ) (m : Additive Lˣ) :
    mapFieldPoints π (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ inc)) = 0 := by
  have ep : Epi (fieldTowerArrow K L ℂ).left := fieldSpecMap_epi L ℂ
  apply restrictPoints_injective B (fieldTowerArrow K L ℂ)
  apply inj
  rw [map_zero,map_zero,← rankArchValueEmbed_base D q π κ s hs φ hμ,
    rankArchValueEmbed_kernel D q π κ s hs φ hμ inc hi]
  rfl
#print axioms rankArchValueEmbed_base
#print axioms rankArchValueEmbed_kernel
#print axioms rankArchValueEmbed_ker
end Q484.Height
