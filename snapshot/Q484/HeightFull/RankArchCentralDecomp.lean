import Q484.HeightFull.ActionPairs
import Q484.HeightFull.MarkedCentralGround

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {G T U : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)

theorem rankArchCentralDecomp (R : schemePoints G O) (f : G ⟶ T) [IsMonHom f]
    (u : O ⟶ U) (s : U ⟶ T) (n : ℕ) (w : O ⟶ T)
    (h : ((Additive.ofMul ((n • R).toMul ≫ f) : schemePoints T O) -
      Additive.ofMul (u ≫ s)).toMul = w)
    {C : Type} [AddCommGroup C] (embed : schemePoints T F →+ C) :
    n • embed (mapFieldPoints f (restrictPoints G (fieldPointArrow K L) R)) =
    embed (Additive.ofMul ((fieldPointArrow K L ≫ u) ≫ s)) +
    embed (Additive.ofMul (fieldPointArrow K L ≫ w)) := by
  have hd : markedGroundMap f (n • R) =
      Additive.ofMul (u ≫ s) + (Additive.ofMul w : schemePoints T O) := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact Additive.toMul.injective h
  rw [← map_nsmul, ← map_nsmul, ← map_nsmul, ← markedOrbitNatural, hd, map_add, map_add,
    Category.assoc]
  rfl

#print axioms rankArchCentralDecomp
end Q484.Height
