import Q484.HeightFull.ActionRankLimit
import Q484.HeightFull.ActionRankPullCover
import Q484.HeightFull.ActionRankPowerIso
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open Q484.JointCrystal


theorem actionRankLimitSpread {K : Type} [Field K] [NumberField K]
    (extend : ActionRankMilneExtension K) (descend : ActionRankLimit K) :
    ActionRankSpread K := by
  intro I J fi fj C G gx cx gp hp arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs
  intro powers binary triple n U sur sigma dom sections
  apply extend C
  intro a ha R₀ r₀ alg₀ loc₀ ext₀ hu₀ Y₀ gy₀ cy₀ proper₀ smooth₀ conn₀ d hd
  obtain ⟨noeth, domain, frac⟩ := actionRankBaseRing a ha R₀ hu₀
  obtain ⟨V,hV,t,ht,hcover⟩ :=
    actionRankStageCover Y₀ (actionRankPowerIso I d) U sur
  apply descend I J C.variety G arrow c ker ki tq tf ts kfp bfp hom sep qc fp qs
    powers binary triple n U sigma dom sections a ha R₀ hu₀ Y₀ d (actionRankPowerIso I d)
    (actionRankPowerIso_hom_π I d) V hV t ht
  intro D l hl s hs R ring alg loc ext hu X Y gx' cx' gy cy proper smooth conn ft
  intro π b base unit hover lift hsec incl e₀ he d₀ hd₀ hproj htor hsep flat kernel P done
  refine done D l s hs R hu X Y π (fun j i => (b j ⁻¹ᵁ V i).toScheme)
    lift incl e₀ d₀ hproj htor hsep flat ?_ ?_ kernel
  · intro i
    filter_upwards with j
    rw [hsec]
    infer_instance
  · filter_upwards with j
    rw [show (fun i => lift j i ≫ (π j).left) = (fun i => (b j ⁻¹ᵁ V i).ι) from funext (hsec j)]
    exact actionRankPullCover (∏ᶜ fun _ : I => Y₀) V t hcover (b j)
      (actionRankPullUnit _ t (b j) _ (base j) (unit j) (hover j))

#print axioms actionRankLimitSpread
end Q484.HeightFull
