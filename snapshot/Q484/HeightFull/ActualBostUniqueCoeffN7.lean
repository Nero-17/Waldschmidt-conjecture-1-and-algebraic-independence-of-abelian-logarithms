import Q484.HeightFull.ActualBostCotangentActual
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} [CharZero K] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostUniqueCoeffN7 (f : ActualArrowOver E F L) :
    ∃! a : Fin F.degree → L, actualBostAll f a := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨a, ha⟩ := actualBostArrowLinearAll f
  exact ⟨a, ha, fun b hb =>
    actualBostValueUnique f
      ((actualBostAllIff f b).mp hb)
      ((actualBostAllIff f a).mp ha)⟩

#print axioms actualBostUniqueCoeffN7
end Q484.HeightFull
