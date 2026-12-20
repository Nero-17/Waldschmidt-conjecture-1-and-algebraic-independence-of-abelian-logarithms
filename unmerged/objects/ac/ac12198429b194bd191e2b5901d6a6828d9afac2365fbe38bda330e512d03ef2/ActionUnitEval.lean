import Q484.HeightFull.ActionLocalSections
import Q484.HeightFull.VectorOpenSquare
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull
namespace Q484.Height
open AffineSpace

variable {K : Type} [Field K] [Algebra K ℂ] (C : AbelianVariety K)
    {T : Over (Spec (.of K))} (π : T ⟶ C.variety)
    {E : Over C.variety.left} {zero : C.variety.left ⟶ E.left}
    (i : Over.mk π.left ⟶ E) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ U : C.variety.left.Opens, y ∈ U ∧ LineChart E zero U)

set_option backward.isDefEq.respectTransparency false in
include complement charts in
theorem action_unit_eval {U : C.variety.left.Opens}
    (e : 𝔸(Unit; U.toScheme) ⟶ E.left) [IsOpenImmersion e]
    (he : e ≫ E.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι)
    (hzero : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ e = U.ι ≫ zero) :
    ∃ s : vectorOpen C U ⟶ T, s ≫ π = vectorOpenMap C U ∧
      ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C U,
        (u ≫ s).left ≫ i.left = homOfVector u.left (fun _ : Unit => 1) ≫ e := by
  obtain ⟨s,⟨h,k⟩,_⟩ := action_local_over_unit π i complement charts e he hzero
  refine ⟨s,h,?_⟩
  intro u
  let v : Spec (.of ℂ) ⟶ U.toScheme := u.left
  change (v ≫ s.left) ≫ i.left = homOfVector v (fun _ : Unit => 1) ≫ e
  rw [Category.assoc,k,← Category.assoc,comp_homOfVector,Category.comp_id]
  simp only [Function.comp_def,map_one]

#print axioms action_unit_eval
end Q484.Height


