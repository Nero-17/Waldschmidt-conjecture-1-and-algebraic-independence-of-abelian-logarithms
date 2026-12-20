import Q484.HeightFull.RankArchCentralDecomp
import Q484.HeightComplex.RankArchCentralPower
import Q484.HeightFull.MarkedUnitKernelBaseChange

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G T U B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T]
    [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)
set_option maxHeartbeats 1200000

theorem rankArchGroundUnit (R : schemePoints G O) (f : G ⟶ T) [IsMonHom f]
    (p : T ⟶ B) [IsMonHom p] (incl : schemeTorus K Unit ⟶ T)
    (s : U ⟶ T) (n : ℕ) (m : Kˣ)
    (u : O ⟶ U) (h : ((Additive.ofMul ((n • R).toMul ≫ f) : schemePoints T O) -
      Additive.ofMul (u ≫ s)).toMul = unitSections K Unit (fun _ => Additive.ofMul m) ≫ incl)
    {A C : Type} [AddCommGroup A] [AddCommGroup C] (embed : schemePoints T F →+ A)
    (exp : ℂ →+ C) (baseC : A →+ C) (ontoC : Function.Surjective baseC)
    (idC : schemePoints B F →+ C) (compat : ∀ y, baseC (embed y) = idC (mapFieldPoints p y))
    (ker : ∀ t : Additive Lˣ, mapFieldPoints p (Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ incl)) = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ}
    (exactness : ∀ z, exp z = 0 ↔ ∃ a, Λ a = z)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1))
    (q : ℂ) (value : A → ℂ → ℂ) (unit : value 0 0 = 1)
    (nz : ∀ y z, exp z = baseC y → value y z ≠ 0)
    (shift : ∀ y z, exp z = baseC y → ∀ a,
      value y (z + Λ a) = value y z * Complex.exp (-(quasi a*q)))
    (D : ℂ → ℂ → ℂ) (smooth : ∀ v, Differentiable ℂ (fun z => D z v))
    (mulValue : ∀ y x z w, exp z = baseC y → exp w = baseC x →
      value (y+x) (z+w) = value y z * value x w * D z w)
    (axis : ∀ t : Additive Lˣ, value (embed (Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ incl))) 0 =
      algebraMap L ℂ (t.toMul : L))
    (sigma : ℂ → ℂ)
    (formula : ∀ (v : O ⟶ U) z, exp z = idC (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ s ≫ p)) →
      value (embed (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ s))) z = sigmaInverse sigma z q)
    (z : ℂ) (hz : exp z = baseC (embed (mapFieldPoints f (restrictPoints G (fieldPointArrow K L) R)))) :
    algebraMap K ℂ (m : K) * sigmaInverse sigma (n • z) q =
      (value (embed (mapFieldPoints f (restrictPoints G (fieldPointArrow K L) R))) z)^n := by
  have hd := rankArchCentralDecomp R f u s n _ h embed
  rw [← Category.assoc (fieldPointArrow K L) (unitSections K Unit _) incl,
    MarkedProjectionData.hpUnitBaseChange] at hd
  refine rankArchCentralPower exp baseC ontoC exactness span q value unit nz shift D smooth mulValue
    _ z hz n sigma _ _ _ hd ?_ ?_ ?_
  · rw [compat,ker,map_zero]
  · rw [axis]
    exact (IsScalarTower.algebraMap_apply K L ℂ (m : K)).symm
  · intro he
    apply formula u
    rw [compat] at he
    rw [← Category.assoc]
    exact he

#print axioms rankArchGroundUnit
end Q484.Height
