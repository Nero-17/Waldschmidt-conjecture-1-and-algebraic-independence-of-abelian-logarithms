import Q484.HeightFull.ActionOrbitTower
import Q484.HeightFull.MarkedGroundUnitGood
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.ActionFieldCover
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull ComplexFactor
open scoped CategoryTheory.MonObj Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G B U : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {I H : Type} [LinearOrder I] [Fintype I] [AddCommGroup H]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

theorem rankArchGroundAvoid (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (R : schemePoints G O) (b : I → (G ⟶ B)) [∀ i, IsMonHom (b i)]
    (φ₀ : schemePoints B O →+ H) {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, upperMarks i → schemePoints B O}
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (b i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n) (i : I) (j : upperMarks i)
    (op : U ⟶ B) (v : O ⟶ U) (hv : v ≫ op = (n • R).toMul ≫ b i) :
    let a := restrictPoints B (fieldTowerArrow K L ℂ) (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ op))
    let m := restrictPoints B (fieldPointArrow K ℂ) (P i j)
    a ≠ 0 ∧ a ≠ m ∧ a ≠ -m := by
  intro a m
  have good := markedGroundUnitGood R b φ₀ ind labels base n hn i
  have eq : a = restrictPoints B (fieldPointArrow K ℂ) (Additive.ofMul ((n • R).toMul ≫ b i)) := by
    apply Additive.toMul.injective
    change fieldTowerArrow K L ℂ ≫ (fieldPointArrow K L ≫ v) ≫ op = fieldPointArrow K ℂ ≫ _
    rw [Category.assoc,hv,← Category.assoc,fieldTowerArrow_comp]
    rfl
  have inj := fieldPoints_injective K ℂ B
  rw [eq]
  exact ⟨fun h => good.1 (inj (h.trans (map_zero _).symm)), fun h => (good.2 j).1 (inj h),
    fun h => (good.2 j).2 (inj (h.trans (map_neg _ _).symm))⟩

#print axioms rankArchGroundAvoid
end Q484.Height
