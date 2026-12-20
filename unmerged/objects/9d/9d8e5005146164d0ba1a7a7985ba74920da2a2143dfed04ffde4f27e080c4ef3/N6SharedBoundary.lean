import Q484.Spectral.N6PriceBoundary
import Q484.Spectral.InjectivePlacementN6
import Q484.HeightFull.N6FluxExtension

namespace Q484.Spectral
open Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1200000

theorem n6IntegralExtension (complete geodesic : Set ImageTarget)
    (extension : n6SpectralExtension complete geodesic)
    (boundary : n6BoundaryIntegral complete) : n6BoundaryIntegral geodesic := by
  intro r nr J fj P x origin i δ hδ H hi hv hc N h rate cost C seq
  apply boundary P x origin i hδ H hi hv hc N h rate cost C
  obtain ⟨mono,lim,rates,he,event⟩ := seq
  refine ⟨mono,lim,rates,he,?_⟩
  filter_upwards [event] with R good
  obtain ⟨hr,hcost,bits,Y,V,hy,hv',sign,bij,approx,price⟩ := good
  refine ⟨hr,hcost,bits,Y,V,hy,hv',sign,bij,approx,?_⟩
  intro T ht q short
  obtain ⟨U,hu,e,dist,preserve⟩ := extension T ht
  have bound := price U hu (e ∘ q) (fun a b => (dist (q a) (q b)).trans_le (short a b))
  convert! (preserve _ q _ V hv').symm.trans_le (by convert! bound using 2 : _ ≤ cost R) using 2

theorem n6SharedBoundary (complete geodesic : Set ImageTarget)
    (sub : geodesic ⊆ complete)
    (data : ∀ T ∈ complete, InjectivePlacementN6 T)
    (extension : n6SpectralExtension complete geodesic)
    (boundary : n6PricedBoundary complete) :
    (∀ T ∈ geodesic, InjectivePlacementN6 T) ∧
      n6BoundaryIntegral complete ∧ n6BoundaryIntegral geodesic := by
  have base : n6BoundaryIntegral complete := n6PriceBoundary (fun T ht => (data T ht).full) boundary
  exact ⟨fun T ht => data T (sub ht),base,n6IntegralExtension complete geodesic extension base⟩

#print axioms n6IntegralExtension
#print axioms n6SharedBoundary
end Q484.Spectral


