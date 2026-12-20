import Q484.Boundary25.Angles
import Q484.Boundary25.Words
import Q484.Boundary25.Errors
import Q484.Spectral.SJActualInjective23

namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

/-- One scale in ATG Lemma 7.1. The incoming legs are enumerated without
repetition. Their range, rather than the enumeration, is fixed on each chamber. -/
def boundary25Sample (S W : Finset (ℝ × ℝ)) (N h : ℕ)
    (rate M C flux : ℝ) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (site : I → ↥S)
    (D : I → Type) (_fd : ∀ j, Fintype (D j))
    (A : Bool × ℝ → Type) (_fa : ∀ d, Fintype (A d)) (leg : ∀ d, A d → I),
    (∀ j, 0 < Fintype.card (D j)) ∧
    (∑ j, log (Fintype.card (D j)) / log 2) ≤ C * N ∧
    (∀ d, Function.Injective (leg d)) ∧
    (∀ d e, (∀ v ∈ W, direction d v ≠ 0) → (∀ v ∈ W, direction e v ≠ 0) →
      (∀ v ∈ W, direction d v < 0 ↔ direction e v < 0) →
      Set.range (leg d) = Set.range (leg e)) ∧
    0 ≤ M ∧
    (∃ Y V : (∀ j, D j) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
      (∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1) ∧
      (∀ d, (∀ v ∈ W, direction d v ≠ 0) →
        Function.Bijective (fun w : {w // Y w ≠ 0} => fun a : A d => w.val (leg d a))) ∧
      (∃ B E : (∀ j, D j) → ℂ,
        (∀ w, Y w = V w + B w + E w) ∧
        (∀ w, ∃ p : ℤ, B w = (2:ℂ)^⌈rate * N⌉₊ * (p:ℂ)) ∧
        (∀ w, ‖E w‖ ≤ (2:ℝ)^(-(rate*N))) ∧
        (∀ w, ∃ a : ℤ, (2:ℂ)^h * E w = (a:ℂ))) ∧
      ∀ T ∈ n6CompleteTargets, ∀ q : ↥S → T.Y,
        (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
        T.cost I (q ∘ site) D V ≤ M) ∧
    flux = ∫ d, ∑ a : A d, direction d (site (leg d a)).val *
      (log (Fintype.card (D (leg d a))) / log 2) ∂directionMeasure

/-- ATG (0a7d702ba75d), Theorem 5.8 (d=2) and Lemma 7.1, pp.16,23,
with the second error of Theorem 6.1 (D=2). The circular measure is half
the sum of the two antipodal half-circle integrals. -/
def ATG58Boundary71Plane25 : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R

theorem sjATG71_of_plane25 (ref : ATG58Boundary71Plane25) :
    sjATG71N7 n6CompleteTargets := by
  intro r nr J fj P x origin i δ hδ H hi hv hc N h rate cost C mono lim rates he hn hf event
  apply ref _ (directionWalls x) hn hv N h rate cost (chamberLegFlux P x origin i δ)
    C mono lim rates he
  filter_upwards [event] with R good
  obtain ⟨hr,sample⟩ := good
  let snap := latticeMeshMap (P R) x origin hr hδ
  obtain ⟨pos,bits,nonneg,Y,V,hy,hv',sign,bij,approx,price⟩ := sample
  refine ⟨N6Port P R, inferInstance, n6PortSite P snap, n6PortDim P (R:=R),
    inferInstance, MeshInputLeg P i R, inferInstance, fun d => n6IncomingPort P i d,
    pos,bits,fun d => n6IncomingPort_injective P i d,
    fun _ _ hd he' hs => boundary25Incoming_chamber P i R hc hd he' hs,
    nonneg,?_,rfl⟩
  refine ⟨fun w => Y ((n6PortWords P snap).symm w),
    fun w => V ((n6PortWords P snap).symm w), ?_, ?_, fun w => sign _,
    fun d hd => sjPortWordsBijective P snap i d Y (bij d hd),
    sjErrorsOnPorts P snap Y V approx, price⟩
  · intro hz
    apply hy
    funext z
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hz (n6PortWords P snap z)
  · intro hz
    apply hv'
    funext z
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hz (n6PortWords P snap z)

end
end Q484.Spectral

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor

theorem firstSpectrumBoundary25 (source : n7PositiveExtension)
    (ref : ATG58Boundary71Plane25) (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ cost, (probeEuclideanTarget cost).ordinary :=
  firstSpectrumActualInjective23 source (sjATG71_of_plane25 ref) plane

#print axioms firstSpectrumBoundary25
end Q484.Crystal.NeroFirstCopy
