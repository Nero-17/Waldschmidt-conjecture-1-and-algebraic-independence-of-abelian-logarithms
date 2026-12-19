import Q484.Spectral.N6CanonicalFlux

namespace Q484.Spectral
open Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000

theorem n7PricedSampleExtension {A B : Set ImageTarget}
    (extn : n6SpectralExtension A B)
    {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)
    (i : J → Bool × ℝ → Fin r) {x : Fin r → ℝ × ℝ} {y : S → ℝ × ℝ}
    {N h : ℕ} {rate cost C : ℝ}
    (sample : n6PricedSample P snap i x B y N h rate cost C) :
    n6PricedSample P snap i x A y N h rate cost C := by
  obtain ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,price⟩ := sample
  refine ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,?_⟩
  intro T ht q short
  obtain ⟨U,hu,e,iso,preserve⟩ := extn T ht
  have nz : (fun w => V ((n6PortWords P snap).symm w)) ≠ 0 := by
    intro hz
    apply hv
    funext z
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using
      congrFun hz (n6PortWords P snap z)
  exact (preserve _ (q ∘ n6PortSite P snap) (n6PortDim P) _ nz).symm.trans_le
    (price U hu (e ∘ q) (fun a b => (iso (q a) (q b)).trans_le (short a b)))

theorem n7PricedBoundaryExtension {A B : Set ImageTarget}
    (extn : n6SpectralExtension A B) (boundary : n6PricedBoundary A) :
    n6PricedBoundary B := by
  intro r nr J fj P x origin i δ hδ H hi hv hc N h rate cost C mono lim rates he hn hf event
  apply boundary P x origin i hδ H hi hv hc N h rate cost C mono lim rates he hn hf
  filter_upwards [event] with R good
  obtain ⟨hr,sample⟩ := good
  exact ⟨hr,n7PricedSampleExtension extn P (latticeMeshMap (P R) x origin hr hδ) i sample⟩

theorem n7ATGBoundary
    (completion : n6SpectralExtension {T | T.ordinary} n6CompleteTargets)
    (boundary : n6PricedBoundary {T | T.ordinary}) :
    n6PricedBoundary n6CompleteTargets :=
  n7PricedBoundaryExtension completion boundary

#print axioms n7PricedSampleExtension
#print axioms n7PricedBoundaryExtension
#print axioms n7ATGBoundary
end Q484.Spectral
