import Q484.MixedSlots.ThreeGridManyRegularN6
import Q484.MixedSlots.ThreeGridTubeN6
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal Q484.Tubes Q484.FourierCut
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
theorem threeGridRealN6 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {D : ℕ} {ι : Type} {E : ι → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (slot : ι → Fin 2 ↪ Fin D)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) :
    ∃ v : Fin D → ℝ, ∀ i, threeGridManyZN6 d e slot i (complexify v) ≠ 0 := by
  let a : Fin D → Fin 2 := fun _ => 1
  have hr := threeGridManyRegularN6 (N := 2) d e slot hi
  dsimp only at hr
  have h := (hr a (fun i => Or.inl (by change ((1 : ℕ) : ZMod 2) ≠ 0; norm_num))).1
  refine ⟨gridPoint a,fun i hn => h i ?_⟩
  change threeGridManyZN6 d e slot i (complexify (gridPoint a)) ∈ _
  rw [hn]
  exact (threeShiftPair (E := fun _ => E i) (fun _ => d i) (fun _ => hi i) 0).lattice.zero_mem
#print axioms threeGridRealN6
end Q484.ChartPhysical

