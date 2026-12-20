import Q484.MixedSlots.ThreeShiftLabels
import Q484.MixedFull.ProductJet
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.ChartPhysical Q484.Mixed WeierstrassCurve.Affine
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.Local
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
local notation "G" => Multiplicative (Fin 6 → ZMod N)

theorem threeGridPlaceLabelsN6 [Normal K L] {M : Type} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
    (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
    (γ : M ≃ₐ[K] M) (J : ℕ) :
    let π := threeGridAction (Equiv.refl G) (U γ)
    (∀ y : G, (π y).toAdd = (U γ).val.mulVec y.toAdd) ∧
    (∀ i, (productPerm 6 J π i).1 = i.1 ∧
      (productPerm 6 J π i).2.toAdd = (U γ).val.mulVec i.2.toAdd) ∧
    ∃ g : L ≃ₐ[K] L, g.restrictNormal M = γ ∧ ∀ y : G, ∀ i : Fin 3,
      torsionTranslate N g (threeShiftLabel d e (Equiv.refl G) y i) =
        threeShiftLabel d e (Equiv.refl G) (π y) i := by
  intro π
  refine ⟨fun _ => rfl, fun _ => ⟨rfl,rfl⟩, ?_⟩
  obtain ⟨g,hg,ht⟩ := threeShiftLabels d e (Equiv.refl G) U hU γ
  exact ⟨g,hg,fun y i => (ht y i).1⟩
#print axioms threeGridPlaceLabelsN6
end Q484.MixedSlots
