import Q484.HeightFull.ActionPolarModel
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem actionPolarTrivial (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (U : C.variety.left.Opens)
    (value : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U → (Spec (.of ℂ) ⟶ L.left))
    (t : 𝔸(Unit; U.toScheme) ≅ pullback L.hom U.ι)
    (overEq : t.hom ≫ pullback.snd L.hom U.ι = (𝔸(Unit; U.toScheme) ↘ U.toScheme))
    (origin : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ t.hom ≫ pullback.fst L.hom U.ι = U.ι ≫ zero)
    (eval : ∀ a h, homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1) ≫ t.hom ≫ pullback.fst L.hom U.ι = value a h) :
    Nonempty (ActionPolarFrame (C := C) L zero U value) := by
  refine ⟨{ chart := t.hom ≫ pullback.fst L.hom U.ι
            overEq := ?_
            origin := origin
            eval := eval }⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, overEq]

#print axioms actionPolarTrivial
end Q484.HeightFull
