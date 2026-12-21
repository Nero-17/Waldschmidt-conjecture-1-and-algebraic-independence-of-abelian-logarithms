import Q484.OneEquation.OrdinaryTargets
import Q484.Tensor.ProbePlaneSeed
open MeasureTheory
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r : ℕ} {J : Type} [Fintype J] {P : ∀ R, J → FixedPorts r R}
    {x : Fin r → ℝ × ℝ} {i : J → Bool × ℝ → Fin r}
    (targets : Set ImageTarget) (H : MeshChamberData P x direction i)
    (origin : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)

def unitTerminalSample {S : Type} [Fintype S] (y : S → ℝ × ℝ) (R : ℕ)
    (snap : ↥(latticeLocations (P R)) → S) (N h : ℕ) (rate cost C : ℝ) : Prop :=
    let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
    0 ≤ cost ∧
    (∑ s, log (Fintype.card (D s)) / log 2) ≤ C * N ∧
    ∃ Y V : (∀ s, D s) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
      (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ d (hd : ∀ v ∈ directionWalls x, direction d v ≠ 0),
        Function.Bijective (fun z : {z // Y z ≠ 0} =>
          (latticeMeshEquiv (H.choice R d hd) snap z.val).2)) ∧
      (∀ z, ∃ p a : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
        (((a : ℝ) / 2 ^ h : ℝ) : ℂ) ∧ |(a : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N))) ∧
      ∀ T ∈ targets, ∀ q : S → T.Y,
        (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (y i) (y j)) →
        T.cost S q D V ≤ cost

def unitTerminalSequence (N h : ℕ → ℕ) (rate cost : ℕ → ℝ) (C : ℝ) : Prop :=
  StrictMono N ∧ Tendsto N atTop atTop ∧ Tendsto rate atTop atTop ∧
  Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) ∧
  ∀ᶠ R in atTop, ∃ hr : 0 < R,
    unitTerminalSample targets H Subtype.val R (latticeMeshMap (P R) x origin hr hδ)
      (N R) (h R) (rate R) (cost R) C

/-- ATG, Theorem 5.8 in dimension two followed by Lemma 7.1.
Use the complete geodesic ordinary targets of the uniform bound,
with unscaled tests on the fixed snapped terminal mesh. -/
def unitTerminalFlux (targets : Set ImageTarget) : Prop :=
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
    unitTerminalSequence targets H origin hδ N h rate cost C →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, chamberLegFlux P x origin i δ R ≤ cost R + loss R

theorem terminalFlux_of_unit
    (sub : targets ⊆ Q484.OneEquation.ordinaryTargets)
    (flux : unitTerminalFlux targets) :
    fixedTerminalFlux Q484.OneEquation.ordinaryTargets := by
  intro r _ J _ P x origin i δ hδ H hi hv hc N h rate cost C seq
  apply flux P x origin i hδ H hi hv hc N h rate cost C
  obtain ⟨hN,hNt,hrt,hht,he⟩ := seq
  refine ⟨hN,hNt,hrt,hht,?_⟩
  filter_upwards [he] with R hR
  obtain ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,hcost⟩ := hR
  refine ⟨hr,hcst,hbits,Y,V,hY,hV,hsign,hbij,happrox,?_⟩
  intro T ht q short
  simpa only [one_mul] using
    (hcost T (sub ht) 1 zero_lt_one q (by simpa only [one_mul] using short))

theorem spectralInputs_of_unit
    (sub : targets ⊆ Q484.OneEquation.ordinaryTargets)
    (flux : unitTerminalFlux targets)
    (plane : ∃ T : ImageTarget, T.ordinary ∧ ∃ p : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (p x) (p y) = cartesianLength x y) :
    fixedTerminalFlux Q484.OneEquation.ordinaryTargets ∧
      ∃ cost, (probeEuclideanTarget cost).ordinary := by
  obtain ⟨T,ord,p,hp⟩ := plane
  exact ⟨terminalFlux_of_unit targets sub flux, probePlaneSeed T ord p hp⟩

#print axioms terminalFlux_of_unit
#print axioms spectralInputs_of_unit
end
end Q484.Spectral
