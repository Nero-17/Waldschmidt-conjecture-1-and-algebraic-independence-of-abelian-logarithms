import Q484.HeightFull.VectorOpenPoint
import Q484.HeightFull.ActionPolarKernel
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

theorem actionPolarExact (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (scale : ∀ X : Over (Spec (.of K)), (X ⟶ schemeTorus K Unit) → (X ⟶ T) → (X ⟶ T))
    (nat : ∀ X Y (f : X ⟶ Y) z y, f ≫ scale Y z y = scale X (f ≫ z) (f ≫ y))
    (atOne : scale (schemeTorus K Unit) (𝟙 _) 1 = inc)
    (hover : ∀ X z y, scale X z y ≫ π = y ≫ π)
    (free : ∀ X (y w : X ⟶ T), y ≫ π = w ≫ π → ∃! z, scale X z y = w)
    (compat : ∀ X z (y w : X ⟶ T), scale X z (y*w) = y * scale X z w)
    (L : Over C.variety.left)
    (i : Over.mk π.left ⟶ L)
    (fiber : ∀ a : E, ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (scalar : ∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (scale _ (unitPoint K ℂ Unit (fun _ => Additive.ofMul l)) y.toMul).left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val)

    : inc ≫ π = 1 ∧
    (∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y) ∧
    (∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val) := by
  have hzero : inc ≫ π = 1 := by
    rw [← atOne,hover,MonObj.one_comp]
  have orbit (X : Over (Spec (.of K))) (z : X ⟶ schemeTorus K Unit) :
      z ≫ inc = scale X z 1 := by
    rw [← atOne,nat,Category.comp_id,MonObj.comp_one]
  have ker (X : Over (Spec (.of K))) (y : X ⟶ T) (hy : y ≫ π = 1) :
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y := by
    have h := free X 1 y (by rw [MonObj.one_comp,hy])
    simp only [orbit]
    exact h
  refine ⟨hzero,ker,?_⟩
  intro y a v hy l
  let z := unitPoint K ℂ Unit (fun _ => Additive.ofMul l)
  change (y.toMul * (z ≫ inc)).left ≫ i.left = _
  rw [orbit,← compat,mul_one]
  exact scalar y a v hy l
#print axioms actionPolarExact
end Q484.HeightFull



