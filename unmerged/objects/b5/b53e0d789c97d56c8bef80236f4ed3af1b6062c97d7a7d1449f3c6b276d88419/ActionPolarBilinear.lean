import Q484.HeightFull.ActionPolarKernelScale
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
variable (π : T ⟶ C.variety) (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L) (r : E)
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + r)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})

structure ActionPolarBilinear (π : T ⟶ C.variety) (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L) (r : E)
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + r)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left}) where
  m : ∀ a : E, (M 0 →ₗ[ℂ] M (0+r)) →ₗ[ℂ]
    ((M a →ₗ[ℂ] M (a+r)) →ₗ[ℂ] (M a →ₗ[ℂ] M (a+r)))
  v0 : M 0 →ₗ[ℂ] M (0+r)
  origin : (1 : Over.mk (fieldSpecMap K ℂ) ⟶ T).left ≫ i.left = (vec 0 v0).val
  kernel : ∀ l : ℂˣ, (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
    (vec 0 ((l : ℂ) • v0)).val
  product : ∀ (y : G) (z : Over.mk (fieldSpecMap K ℂ) ⟶ T) a v w,
    y.toMul.left ≫ i.left = (vec a v).val → z.left ≫ i.left = (vec 0 w).val →
    (y.toMul * z).left ≫ i.left = (vec a (m a w v)).val

variable {π inc L i r M vec}
theorem ActionPolarBilinear.scalar (D : ActionPolarBilinear (C:=C) π inc L i r M vec) :
    ∀ y : G, ∀ (a : E) (v : M a →ₗ[ℂ] M (a+r)), y.toMul.left ≫ i.left = (vec a v).val →
      ∀ l : ℂˣ, (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
        (vec a ((l : ℂ) • v)).val := by
  intro y a v h l
  have hu := D.product y 1 a v D.v0 h D.origin
  rw [mul_one] at hu
  have hv : D.m a D.v0 v = v := (vec a).injective (Subtype.ext (hu.symm.trans h))
  rw [D.product y _ a v _ h (D.kernel l), map_smul, LinearMap.smul_apply, hv]

#print axioms ActionPolarBilinear.scalar
end Q484.HeightFull


