import Q484.HeightFull.ActionPolarBilinear
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
    [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
noncomputable def picSourceBilinear (π : T ⟶ C.variety) (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L) (r : E)
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + r)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (coord : ℂ ≃ₗ[ℂ] (M 0 →ₗ[ℂ] M (0+r)))
    (origin : (1 : Over.mk (fieldSpecMap K ℂ) ⟶ T).left ≫ i.left = (vec 0 (coord 1)).val)
    (kernel : ∀ l : ℂˣ, (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
      (vec 0 (coord (l : ℂ))).val)
    (product : ∀ (y : G) (z : Over.mk (fieldSpecMap K ℂ) ⟶ T) a v w,
      y.toMul.left ≫ i.left = (vec a v).val → z.left ≫ i.left = (vec 0 w).val →
      (y.toMul * z).left ≫ i.left = (vec a (coord.symm w • v)).val) :
    ActionPolarBilinear (C:=C) π inc L i r M vec where
  m a := (LinearMap.lsmul ℂ (M a →ₗ[ℂ] M (a+r))).comp coord.symm.toLinearMap
  v0 := coord 1
  origin := origin
  kernel l := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact kernel l
  product := product

#print axioms picSourceBilinear
end Q484.HeightFull
