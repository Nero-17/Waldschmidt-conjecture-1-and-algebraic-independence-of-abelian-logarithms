import Q484.Rank.ClosedGroupObject
namespace Q484.Curve
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

theorem sectionTwelveSplitGroupN7 {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {U P : C} [GrpObj P] [IsCommMonObj P]
    (t : U ⟶ P) (s : P ⟶ U) (hts : t ≫ s = 𝟙 U)
    (r : P ⟶ P) [IsMonHom r] (hst : s ≫ t = r) :
    ∃ (_ : GrpObj U) (_ : IsCommMonObj U), IsMonHom t := by
  have mt : Mono t := by
    constructor
    intro W a b he
    have eq := congrArg (fun k : W ⟶ P => k ≫ s) he
    simpa only [Category.assoc, hts, Category.comp_id] using eq
  have tr : t ≫ r = t := by rw [← hst,← Category.assoc,hts,Category.id_comp]
  refine Q484.Rank.closedGroupObject t ((1 : 𝟙_ C ⟶ P) ≫ s)
    (((fst U U ≫ t) * (snd U U ≫ t)) ≫ s) (t⁻¹ ≫ s) ?_ ?_ ?_
  · rw [Category.assoc,hst,MonObj.one_comp]
  · rw [Category.assoc,hst,MonObj.mul_comp,Category.assoc,Category.assoc,tr]
  · rw [Category.assoc,hst,GrpObj.inv_comp,tr]

#print axioms sectionTwelveSplitGroupN7
end Q484.Curve
