import Q484.HeightFull.MarkedTowerBases
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Division Q484.Geometry Q484.Main Q484.Signed Q484.Scales Q484.Readout

theorem rankStopAxisInjective {J K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ]
    {S : J → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    {Cplx : J → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (axis₀ : ∀ j (m : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))) 0 =
      algebraMap L ℂ (m.toMul : L))
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L)
    (hinc : ∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) :
    ∀ j, Function.Injective (incMap j) := by
  intro j x y h
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap L ℂ).injective
  rw [← axis₀ j x, ← axis₀ j y, ← hinc, ← hinc, h]

#print axioms rankStopAxisInjective
end Q484.Height

