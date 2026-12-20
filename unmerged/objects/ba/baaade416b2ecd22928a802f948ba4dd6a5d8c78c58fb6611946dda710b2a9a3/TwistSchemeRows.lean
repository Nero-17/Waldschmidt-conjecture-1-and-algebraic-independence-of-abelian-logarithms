import Q484.HeightFull.MarkedLineModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : J → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]

theorem twist_scheme_rows
    (a : I → (G ⟶ B)) [∀ i, IsMonHom (a i)]
    (f : ∀ j, G ⟶ S j) [∀ j, IsMonHom (f j)]
    (c : schemeTorus K J ⟶ G) (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (proj : ∀ i, c ≫ a i = 1)
    (axes : ∀ j, c ≫ f j = torusProjection K J j ≫ incl j)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) (ω : J → Kˣ) :
    ∃ R' : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
      (∀ i, mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R') =
        mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R)) ∧
      ∀ j, mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R') =
        mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R) +
        Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul
          (Units.map (algebraMap K L).toMonoidHom (ω j)⁻¹)) ≫ incl j) := by
  let z := fun j => Additive.ofMul (ω j)⁻¹
  let U := Additive.ofMul (unitSections K J z ≫ c)
  let t := fun j => Additive.ofMul (Units.map (algebraMap K L).toMonoidHom (z j).toMul)
  have ht : fieldPointArrow K L ≫ unitSections K J z = unitPoint K L J t := by
    apply Over.OverMorphism.ext
    exact unitSections_change K L J z
  refine ⟨R + U,?_,?_⟩
  · intro i
    rw [map_add,map_add]
    suffices mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) U) = 0 by rw [this,add_zero]
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ unitSections K J z ≫ c) ≫ a i = 1
    rw [Category.assoc,Category.assoc,proj,MonObj.comp_one,MonObj.comp_one]
  · intro j
    rw [map_add,map_add]
    congr 1
    apply Additive.toMul.injective
    change (fieldPointArrow K L ≫ unitSections K J z ≫ c) ≫ f j =
      unitPoint K L Unit (fun _ => t j) ≫ incl j
    rw [← Category.assoc,ht,Category.assoc,axes,← Category.assoc,unitPoint_projection]
#print axioms twist_scheme_rows
end Q484.Height
