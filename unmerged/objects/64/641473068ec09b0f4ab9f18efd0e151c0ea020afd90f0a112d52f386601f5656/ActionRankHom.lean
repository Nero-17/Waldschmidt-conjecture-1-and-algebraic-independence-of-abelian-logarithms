import Q484.HeightFull.ActionRankMap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actionRankHom {I D : Type} [Finite I] (l : Filter D)
    {R : D → Type} [∀ d, CommRing (R d)]
    (X Y : ∀ d, Over (Spec (.of (R d)))) [∀ d, GrpObj (X d)]
    [∀ d, GrpObj (Y d)] [∀ d, IsCommMonObj (Y d)]
    (π : ∀ d, X d ⟶ (∏ᶜ fun _ : I => Y d))
    (one : ∀ j : I, ∀ᶠ d in l,
      (1 : 𝟙_ (Over (Spec (.of (R d)))) ⟶ X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) = 1)
    (mul : ∀ j : I, ∀ᶠ d in l,
      (fst (X d) (X d) * snd (X d) (X d)) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j) =
      (fst (X d) (X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j)) *
      (snd (X d) (X d) ≫ (π d ≫ Pi.π (fun _ : I => Y d) j))) :
    ∀ᶠ d in l, letI := actionRankPi I (Y d); IsMonHom (π d) := by
  filter_upwards [eventually_all.mpr one,eventually_all.mpr mul] with d ho hm
  letI := actionRankPi I (Y d)
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y d) i) := actionRankPi_hom I (Y d)
  letI : ∀ i, IsMonHom (π d ≫ Pi.π (fun _ : I => Y d) i) := by
    intro i
    constructor
    · rw [MonObj.one_eq_one,MonObj.one_eq_one]
      exact ho i
    · rw [MonObj.mul_eq_mul,MonObj.mul_eq_mul,MonObj.comp_mul]
      simpa using hm i
  exact actionRankMap (π d)

#print axioms actionRankHom
end Q484.HeightFull
