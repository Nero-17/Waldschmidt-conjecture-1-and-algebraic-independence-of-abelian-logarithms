import N50_Plane
import Q484Recovery114
import Q484Recovery117

namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation Q484.Unnumbered20 Real MeasureTheory Filter Topology
open scoped Classical
set_option maxHeartbeats 2200000

/-- ATG 0a7d702ba75d, Lemma 7.1, using Theorem 5.8 in dimension two
and Theorem 6.1 with D = 2. Only the terminal pricing test is changed.
In particular different legs may occupy the very same terminal. -/
theorem n50_fluxLemma (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (S W : Finset (ℝ × ℝ)) (hS : S.Nonempty) (hW : ∀ v ∈ W, v ≠ 0)
    (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ)
    (mono : StrictMono N) (lim : Tendsto N atTop atTop)
    (rates : Tendsto rate atTop atTop)
    (den : Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0))
    (samples : ∀ᶠ R in atTop,
      ∃ (I : Type) (_fi : Fintype I) (site : I → ↥S)
        (D : I → Type) (_fd : ∀ j, Fintype (D j))
        (A : Bool × ℝ → Type) (_fa : ∀ d, Fintype (A d)) (leg : ∀ d, A d → I),
        (∀ j, 0 < Fintype.card (D j)) ∧
        (∑ j, log (Fintype.card (D j)) / log 2) ≤ C * N R ∧
        (∀ d, Function.Injective (leg d)) ∧
        (∀ d e, (∀ v ∈ W, direction d v ≠ 0) → (∀ v ∈ W, direction e v ≠ 0) →
          (∀ v ∈ W, direction d v < 0 ↔ direction e v < 0) →
          Set.range (leg d) = Set.range (leg e)) ∧
        0 ≤ M R ∧
        (∃ Y V B E : (∀ j, D j) → ℂ, Y ≠ 0 ∧ V ≠ 0 ∧
          (∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1) ∧
          (∀ d, (∀ v ∈ W, direction d v ≠ 0) →
            Function.Bijective (fun w : {w // Y w ≠ 0} => fun a : A d => w.val (leg d a))) ∧
          (∀ w, Y w = V w + B w + E w) ∧
          (∀ w, ∃ p : ℤ, B w = (2:ℂ)^⌈rate R * N R⌉₊ * (p:ℂ)) ∧
          (∀ w, ‖E w‖ ≤ (2:ℝ)^(-(rate R * N R))) ∧
          (∀ w, ∃ a : ℤ, (2:ℂ)^(h R) * E w = (a:ℂ)) ∧
          ∀ f : ProbeImage, targetImages ordinaryTargets f →
            f.cost I (Subtype.val ∘ site) D V ≤ M R) ∧
        flux R = ∫ d, ∑ a : A d, direction d (site (leg d a)).val *
          (log (Fintype.card (D (leg d a))) / log 2) ∂directionMeasure) :
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R := by
  apply boundary S W hS hW N h rate M flux C mono lim rates den
  filter_upwards [samples] with R sample
  obtain ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hm,
    ⟨Y,V,B,E,hy,hv,sign,bij,eq,div,small,integral,price⟩,hf⟩ := sample
  refine ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hm,
    ⟨Y,V,hy,hv,sign,bij,⟨B,E,eq,div,small,integral⟩,?_⟩,hf⟩
  intro T ht q hq
  obtain ⟨f,_,ho,read⟩ := n50_recovery117 extension comparison
    (Subtype.val : ↥S → ℝ × ℝ) T ht q hq
  exact (read I site D V).2.2 (M R) (price f ho)

/-- The fixed mesh specialization for either of the two original target sets.
Each conclusion uses its own target set at every scale. -/
theorem n50_flux_chambers (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25) :
    chamberLegFluxLaw (targetImages ordinaryTargets) ∧
    chamberLegFluxLaw (targetImages completeOrdinaryTargetsN6) := by
  obtain ⟨ord,_,ext,flux,_⟩ := n50_plane extension comparison boundary flat
  obtain ⟨_,_,ord',kir',flux'⟩ := n50_recovery114 extension comparison boundary
  exact ⟨chamberLegFlux_of_terminal ordinaryTargets ord ext flux,
    chamberLegFlux_of_terminal completeOrdinaryTargetsN6 ord'
      (fun T ht => ImageTarget.kirszbraun.extension (kir' T ht)) flux'⟩

#print axioms n50_fluxLemma
#print axioms n50_flux_chambers
end Q484.Spectral
