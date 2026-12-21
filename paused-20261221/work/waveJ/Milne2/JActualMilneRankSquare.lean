import JActualMilnePowerGroupIso
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneRankSquare {P Q W : AbelianVariety ℚ}
    (e : P.variety ≅ Q.variety) (a : W.variety ⟶ Q.variety) :
    IsPullback (𝟙 W.variety.left) a.left (a ≫ e.inv).left e.inv.left := by
  change IsPullback (𝟙 W.variety.left) a.left (a.left ≫ e.inv.left) e.inv.left
  have comm : 𝟙 W.variety.left ≫ a.left ≫ e.inv.left = a.left ≫ e.inv.left :=
    Category.id_comp _
  refine ⟨⟨comm⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk _ (fun s => s.fst) ?_ ?_ ?_
  · intro s
    exact Category.comp_id _
  · intro s
    apply (cancel_mono e.inv.left).mp
    rw [Category.assoc]
    exact s.condition
  · intro s m hm _
    simpa only [Category.comp_id] using hm

end Q484.Main
