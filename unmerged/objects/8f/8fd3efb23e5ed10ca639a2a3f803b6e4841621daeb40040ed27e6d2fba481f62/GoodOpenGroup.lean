import Q484.HeightFull.GenericModel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory
namespace Q484.Height
noncomputable section

set_option maxHeartbeats 1200000
variable {U V W : Scheme.{0}} (X : Over W) (u : U ⟶ W) (b : V ⟶ U)
    (a : V ⟶ W) (h : b ≫ u = a)

def goodOpenIso (h : b ≫ u = a) :
    (Over.pullback b).obj ((Over.pullback u).obj X) ≅ (Over.pullback a).obj X :=
  ((Over.pullbackComp b u).app X).symm ≪≫ eqToIso (by subst a; rfl)

include h in
theorem goodOpenIso_fst :
    (goodOpenIso X u b a h).hom.left ≫ pullback.fst X.hom a =
      pullback.fst ((Over.pullback u).obj X).hom b ≫ pullback.fst X.hom u := by
  subst a
  simp [goodOpenIso, Over.pullbackComp]

theorem goodOpenTransport {A B : Over V} [GrpObj A] [IsCommMonObj A] (e : A ≅ B) :
    letI := GrpObj.ofIso e
    IsCommMonObj B ∧ IsMonHom e.hom := by
  let _ := GrpObj.ofIso e
  refine ⟨⟨?_⟩, inferInstance⟩
  change _ ≫ (e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom = (e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom
  rw [← BraidedCategory.braiding_naturality_assoc, ← Category.assoc (β_ A A).hom,
    IsCommMonObj.mul_comm]

include h in
theorem goodOpenGroup [GrpObj ((Over.pullback u).obj X)]
    [IsCommMonObj ((Over.pullback u).obj X)] :
    letI := GrpObj.ofIso (goodOpenIso X u b a h)
    IsCommMonObj ((Over.pullback a).obj X) ∧ IsMonHom (goodOpenIso X u b a h).hom :=
  goodOpenTransport (goodOpenIso X u b a h)

end
end Q484.Height
