import Q484.Spectral.N6PortPrice
import Q484.Spectral.N6FluxLegs
import Q484.Spectral.N6FluxBoundary
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
variable {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)
    (i : J → Bool × ℝ → Fin r)
def n6PricedSample (x : Fin r → ℝ × ℝ) (targets : Set ImageTarget) (y : S → ℝ × ℝ)
    (N h : ℕ) (rate cost C : ℝ) : Prop :=
    (∀ u : N6Port P R, 0 < Fintype.card (ZMod (P R u.1).m)) ∧
    (∑ u : N6Port P R, log (Fintype.card (ZMod (P R u.1).m)) / log 2) ≤ C * N ∧
    let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
    0 ≤ cost ∧
    ∃ Y V : (∀ s, D s) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
      (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ t, (∀ v ∈ directionWalls x, direction t v ≠ 0) →
        Function.Bijective (fun z : {z // Y z ≠ 0} =>
          fun u : MeshInputLeg P i R t => n6PortWords P snap z.val (n6IncomingPort P i t u))) ∧
      (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
        (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
      ∀ T ∈ targets, ∀ q : S → T.Y,
        (∀ a b, T.dist (q a) (q b) ≤ cartesianLength (y a) (y b)) →
        T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P)
          (fun w => V ((n6PortWords P snap).symm w)) ≤ cost

theorem n6PriceSample [Nonempty S] {x : Fin r → ℝ × ℝ}
    (H : MeshChamberData P x direction i) {targets : Set ImageTarget}
    (data : ∀ T ∈ targets, PositivePlacementData T)
    {y : S → ℝ × ℝ} {N h : ℕ} {rate cost C : ℝ}
    (sample : unitTerminalSample targets H y R snap N h rate cost C) :
    n6PricedSample P snap i x targets y N h rate cost C := by
  obtain ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,price⟩ :=
    n6PortSample P snap i H targets y N h rate cost C sample
  refine ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,?_⟩
  intro T ht q short
  rw [n6PortPrice P snap (data T ht) q V hv]
  exact price T ht q short

def n6PricedBoundary (targets : Set ImageTarget) : Prop :=
  ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ)
    (H : MeshChamberData P x direction i), (∀ e, Measurable (i e)) →
    (∀ v ∈ directionWalls x, v ≠ 0) →
    (∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e) →
    ∀ (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ),
    StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ).Nonempty →
    Set.Finite (sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ : Set (ℝ × ℝ)) →
    (∀ᶠ R in atTop, ∃ hr : 0 < R,
      n6PricedSample P (latticeMeshMap (P R) x origin hr hδ) i x targets Subtype.val
        (N R) (h R) (rate R) (cost R) C) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, 
      ((∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (true,θ)) +
       (∫ θ in Set.Ioc (0:ℝ) π, n6IncomingFlux P x origin i δ R (false,θ))) / 2 ≤ cost R + loss R

theorem n6PriceBoundary {targets : Set ImageTarget}
    (data : ∀ T ∈ targets, PositivePlacementData T)
    (boundary : n6PricedBoundary targets) : n6BoundaryIntegral targets := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  obtain ⟨hne,hfinite,legs⟩ := n6FluxLegs targets H origin hδ seq
  refine boundary P x origin i hδ H hi hv hc N h rate cost C
    seq.1 seq.2.1 seq.2.2.1 seq.2.2.2.1 hne hfinite ?_
  haveI : Nonempty ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) :=
    ⟨⟨hne.choose,hne.choose_spec⟩⟩
  filter_upwards [legs] with R hR
  obtain ⟨hr,_,_,sample⟩ := hR
  exact ⟨hr,n6PriceSample P (latticeMeshMap (P R) x origin hr hδ) i H data sample⟩

#print axioms n6PriceSample
#print axioms n6PriceBoundary
end
end Q484.Spectral

