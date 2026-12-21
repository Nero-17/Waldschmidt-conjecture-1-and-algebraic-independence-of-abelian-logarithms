import JActualMilneTerminalSample
import JOrdinaryAppLift
import JActualAppNextTargets
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.OneEquation Real Filter Topology
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneCompleteOrdinarySubset : completeOrdinaryTargetsN6 ⊆ ordinaryTargets := by
  intro T ht
  obtain ⟨m,c,n,metric,geo⟩ := ht.2
  exact ⟨ht.1,Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)⟩

theorem milneCompletePullback (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (y : S → ℝ × ℝ) (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    (a : ℝ) (ha : 0 < a) (q : S → T.Y)
    (hq : ∀ i j, a * T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) :
    ∃ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f ∧ targetImages ordinaryTargets f ∧
      ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        f.cost S y D V = a * T.cost S q D V := by
  obtain ⟨U,hu,_,e,he,hprice⟩ := ordinaryIsometricLift extension comparison T ht
  have hc : U ∈ completeOrdinaryTargetsN6 := hu
  have ho : U ∈ ordinaryTargets := milneCompleteOrdinarySubset hc
  obtain ⟨p,hp,short⟩ := ImageTarget.kirszbraun.extension ho.2 S y a ha (e ∘ q) (by
    intro i j
    simpa only [Function.comp_apply,he] using hq i j)
  obtain ⟨f,hf⟩ := targetPullback U ho.1 a ha p short
  refine ⟨f,⟨U,hc,a,p,hf⟩,⟨U,ho,a,p,hf⟩,?_⟩
  intro D _ V
  rw [hf.value,hp,hprice S q D V]

end Q484.Spectral
