import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {J : Type} {V W : J → Scheme.{0}} {Y Y' P : Scheme.{0}}

theorem actionRankSchemeOpen (g : ∀ j, V j ⟶ Y) (b : Y' ⟶ Y)
    (a : ∀ j, W j ⟶ V j) (i : ∀ j, W j ⟶ Y')
    (comm : ∀ j, i j ≫ b = a j ≫ g j)
    (cover : ∀ y : Y', ∃ j, y ∈ Set.range (i j))
    {p : P ⟶ Y'} {q : P ⟶ ∐ V} (sq : IsPullback p q b (Sigma.desc g)) :
    Surjective p := by
  constructor
  intro y
  obtain ⟨j,z,rfl⟩ := cover y
  have h : i j ≫ b = (a j ≫ Sigma.ι V j) ≫ Sigma.desc g := by
    rw [Category.assoc,Sigma.ι_comp_desc,comm]
  refine ⟨sq.lift _ _ h z,?_⟩
  rw [← Scheme.Hom.comp_apply,sq.lift_fst]

theorem actionRankSchemeOpenBase (g : ∀ j, V j ⟶ Y) (b : Y' ⟶ Y)
    (cover : ∀ y : Y', ∃ j, y ∈ Set.range (pullback.fst b (g j))) :
    Surjective (pullback.fst b (Sigma.desc g)) :=
  actionRankSchemeOpen g b (fun j => pullback.snd b (g j))
    (fun j => pullback.fst b (g j)) (fun _ => pullback.condition) cover
    (IsPullback.of_hasPullback b (Sigma.desc g))

#print axioms actionRankSchemeOpen
#print axioms actionRankSchemeOpenBase
end Q484.HeightFull
