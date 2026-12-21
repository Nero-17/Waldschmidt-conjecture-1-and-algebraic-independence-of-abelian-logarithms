import Q484.Geometry.Milne

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (B : AbelianVariety K)

theorem two_fiber_finite (milne : B.MilneFiniteFlat)
    {T : Scheme} (o : T ⟶ B.variety.left) :
    IsFinite (pullback.snd (B.multiplication 2).left o) := by
  haveI : IsFinite (B.multiplication 2).left := (milne 2 (by decide)).1
  infer_instance

theorem two_fiber_finite_flat (milne : B.MilneFiniteFlat)
    {T : Scheme} (o : T ⟶ B.variety.left) :
    IsFinite (pullback.snd (B.multiplication 2).left o) ∧
      Flat (pullback.snd (B.multiplication 2).left o) := by
  haveI : Flat (B.multiplication 2).left := (milne 2 (by decide)).2
  exact ⟨B.two_fiber_finite milne o, by infer_instance⟩

theorem two_fiber_affine (milne : B.MilneFiniteFlat)
    {T : Scheme} [IsAffine T] (o : T ⟶ B.variety.left) :
    IsAffine (pullback (B.multiplication 2).left o) := by
  haveI := B.two_fiber_finite milne o
  exact isAffine_of_isAffineHom (pullback.snd (B.multiplication 2).left o)

end Q484.Geometry.AbelianVariety
