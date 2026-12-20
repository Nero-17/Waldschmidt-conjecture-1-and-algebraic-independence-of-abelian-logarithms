import Q484.Spectral.SJBoundaryN7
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
def sjTestN7 (x : Fin r → ℝ × ℝ) (targets : Set ImageTarget) (y : S → ℝ × ℝ)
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
      (∃ B E : (∀ s, D s) → ℂ,
        (∀ z, Y z = V z + B z + E z) ∧
        (∀ z, ∃ p : ℤ, B z = (2:ℂ)^⌈rate * N⌉₊ * (p:ℂ)) ∧
        (∀ z, ‖E z‖ ≤ (2:ℝ)^(-(rate*N))) ∧
        (∀ z, ∃ a : ℤ, (2:ℂ)^h * E z = (a:ℂ))) ∧
      ∀ T ∈ targets, ∀ q : S → T.Y,
        (∀ a b, T.dist (q a) (q b) ≤ cartesianLength (y a) (y b)) →
        T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P)
          (fun w => V ((n6PortWords P snap).symm w)) ≤ cost

def sjATG71N7 (targets : Set ImageTarget) : Prop :=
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
      sjTestN7 P (latticeMeshMap (P R) x origin hr hδ) i x targets Subtype.val
        (N R) (h R) (rate R) (cost R) C) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, 
      chamberLegFlux P x origin i δ R ≤ cost R + loss R

theorem sjTestOfPriceN7 {x : Fin r → ℝ × ℝ} {targets : Set ImageTarget}
    {y : S → ℝ × ℝ} {N h : ℕ} {rate cost C : ℝ}
    (sample : n6PricedSample P snap i x targets y N h rate cost C) :
    sjTestN7 P snap i x targets y N h rate cost C := by
  obtain ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,approx,price⟩ := sample
  refine ⟨pos,bits,hc,Y,V,hy,hv,sign,bij,?_,price⟩
  choose p a eq small using approx
  refine ⟨fun z => ((2 ^ ⌈rate * N⌉₊ * (p z : ℝ) : ℝ) : ℂ),
    fun z => (((a z : ℝ) / 2 ^ h : ℝ) : ℂ),eq,?_,?_,?_⟩
  · intro z
    exact ⟨p z,by push_cast; rfl⟩
  · intro z
    simpa only [Complex.norm_real, Real.norm_eq_abs] using small z
  · intro z
    refine ⟨a z,?_⟩
    push_cast
    field_simp

theorem sjBoundaryOfATG71N7 {targets : Set ImageTarget}
    (h71 : sjATG71N7 targets) : n6PricedBoundary targets := by
  intro r nr J fj P x origin i δ hδ H hi hv hc N h rate cost C mono lim rates he hn hf event
  obtain ⟨loss,small,flux⟩ := h71 P x origin i hδ H hi hv hc N h rate cost C
    mono lim rates he hn hf (by
      filter_upwards [event] with R good
      obtain ⟨hr,sample⟩ := good
      exact ⟨hr,sjTestOfPriceN7 P _ i sample⟩)
  refine ⟨loss,small,?_⟩
  filter_upwards [flux] with R good
  rw [← n6LayerIntegral P x origin i δ R hi]
  exact good
#print axioms sjBoundaryOfATG71N7
end
end Q484.Spectral

