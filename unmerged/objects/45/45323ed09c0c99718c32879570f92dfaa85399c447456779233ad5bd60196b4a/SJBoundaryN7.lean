import Q484.Spectral.SJZeroN7

namespace Q484.Spectral
open Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000

theorem sjSampleN7 
    
    {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] [Nonempty S] (snap : ↥(latticeLocations (P R)) → S)
    (i : J → Bool × ℝ → Fin r) {x : Fin r → ℝ × ℝ} {y : S → ℝ × ℝ}
    {N h : ℕ} {rate cost C : ℝ}
    (sample : n6PricedSample P snap i x n6CompleteTargets y N h rate cost C) :
    n6PricedSample P snap i x {T | T.ordinary} y N h rate cost C := by
  obtain ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,price⟩ := sample
  refine ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,?_⟩
  intro T ht q short
  obtain ⟨U,hu,p,iso,preserve⟩ := sjFinitePlacementN7 (T:=T) ht q
  have nz : (fun w => V ((n6PortWords P snap).symm w)) ≠ 0 := by
    intro hz
    apply hv
    funext z
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using
      congrFun hz (n6PortWords P snap z)
  exact (preserve _ (n6PortSite P snap) (n6PortDim P) _ nz).trans
    (price U hu p (fun a b => (iso a b).trans (short a b)))

theorem sjBoundaryN7 
     (boundary : n6PricedBoundary {T | T.ordinary}) :
    n6PricedBoundary n6CompleteTargets := by
  intro r nr J fj P x origin i δ hδ H hi hv hc N h rate cost C mono lim rates he hn hf event
  apply boundary P x origin i hδ H hi hv hc N h rate cost C mono lim rates he hn hf
  filter_upwards [event] with R good
  obtain ⟨hr,sample⟩ := good
  haveI : Nonempty ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact ⟨hr,sjSampleN7 P (latticeMeshMap (P R) x origin hr hδ) i sample⟩

#print axioms sjBoundaryN7
end Q484.Spectral
