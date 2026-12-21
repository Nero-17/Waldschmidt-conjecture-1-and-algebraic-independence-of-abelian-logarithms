import Q484.HeightFull.ActionRankPi
import Q484.HeightFull.LineKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {I D : Type} [Finite I] (l : Filter D)
    {R : D → Type} [∀ d, CommRing (R d)]
    (X Y : ∀ d, Over (Spec (.of (R d))))
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)]
    (π : ∀ d, X d ⟶ (∏ᶜ fun _ : I => Y d))
    {T : ∀ d, Over (Spec (.of (R d)))} (incl : ∀ d, T d ⟶ X d)

theorem actionRankZero (hz : ∀ j : I, ∀ᶠ d in l,
    incl d ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Y d)) :
    ∀ᶠ d in l, letI := actionRankPi I (Y d); incl d ≫ π d =
      lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)) := by
  filter_upwards [eventually_all.mpr hz] with d h
  letI := actionRankPi I (Y d)
  haveI : ∀ j, IsMonHom (Pi.π (fun _ : I => Y d) j) := actionRankPi_hom I (Y d)
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, MonObj.one_comp]
  exact h j

theorem actionRankZeroOne (hz : ∀ j : I, ∀ᶠ d in l,
    incl d ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) = 1) :
    ∀ᶠ d in l, letI := actionRankPi I (Y d); incl d ≫ π d =
      lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y d)) := by
  apply actionRankZero l X Y π incl
  intro j
  filter_upwards [hz j] with d h
  rw [MonObj.comp_one]
  exact h

#print axioms actionRankZero
#print axioms actionRankZeroOne
end Q484.HeightFull
