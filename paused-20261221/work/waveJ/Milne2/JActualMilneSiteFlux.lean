import JActualMilneSitePrice
import JActualMilneNetwork
namespace Q484.Spectral
open Real Filter Topology Q484.Tensor MeasureTheory Q484.Unnumbered20
open scoped Classical
set_option maxHeartbeats 1600000

def milneSiteSample (S W : Finset (ℝ × ℝ)) (N h : ℕ)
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
    (∃ Y V : (∀ j, D j) → ℂ, Y ≠ 0 ∧
      (∀ w, Y w = 0 ∨ Y w = 1 ∨ Y w = -1) ∧
      (∀ d, (∀ v ∈ W, direction d v ≠ 0) →
        Function.Bijective (fun w : {w // Y w ≠ 0} => fun a : A d => w.val (leg d a))) ∧
      (∃ B E : (∀ j, D j) → ℂ,
        (∀ w, Y w = V w + B w + E w) ∧
        (∀ w, ∃ p : ℤ, B w = (2:ℂ)^⌈rate * N⌉₊ * (p:ℂ)) ∧
        (∀ w, ‖E w‖ ≤ (2:ℝ)^(-(rate*N))) ∧
        (∀ w, ∃ a : ℤ, (2:ℂ)^h * E w = (a:ℂ))) ∧
      ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
        f.cost I (Subtype.val ∘ site) D V ≤ M) ∧
    flux = ∫ d, ∑ a : A d, direction d (site (leg d a)).val *
      (log (Fintype.card (D (leg d a))) / log 2) ∂directionMeasure

theorem milneBoundaryOfSite (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S W : Finset (ℝ × ℝ)} {N h : ℕ} {rate M C flux : ℝ} (hp : 0 < rate * N)
    (sample : milneSiteSample S W N h rate M C flux) :
    boundary25Sample S W N h rate M C flux := by
  obtain ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,sign,bij,errors,cost⟩,hf⟩ := sample
  exact milneSampleFromNetwork hp ⟨I,fi,site,D,fd,A,fa,leg,pos,bits,inj,chamber,hM,
    ⟨Y,V,hy,sign,bij,errors,milneSitePrice extension comparison Subtype.val site D V cost⟩,hf⟩

theorem milneSiteFlux (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (S W : Finset (ℝ × ℝ)) (hs : S.Nonempty) (hw : ∀ v ∈ W, v ≠ 0)
    (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ)
    (mono : StrictMono N) (hr : Tendsto rate atTop atTop)
    (den : Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0))
    (ev : ∀ᶠ R in atTop, milneSiteSample S W (N R) (h R) (rate R) (M R) C (flux R)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R := by
  refine boundary S W hs hw N h rate M flux C mono mono.tendsto_atTop hr den ?_
  filter_upwards [ev,hr.eventually (eventually_gt_atTop 0),
    mono.tendsto_atTop.eventually (eventually_gt_atTop 0)] with R sample hr' hn
  exact milneBoundaryOfSite extension comparison (by positivity) sample

#print axioms milneSiteFlux
end Q484.Spectral
