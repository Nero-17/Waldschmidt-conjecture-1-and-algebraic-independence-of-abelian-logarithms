import Q484.HeightGrid.StationGridMultiplier
import Q484.SignedFull.DirectGridResidual
namespace Q484.HeightGrid
open NumberField IsDedekindDomain Filter Q484.Scales Q484.Smooth Q484.Quant
open Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Tensor Q484.MovingCompare
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Crystal
theorem eventual_chosen_grid_multiplier {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ) {α a : ℝ} (hα : 0 < α) (ha : α < a)
    (k e : ℕ) (B c : ℝ) :
    ∀ᶠ idx in atTop,
      let Q := upperQ α (μ idx) (Δ idx)
      ∃ n : ℕ, ∀ {F State : Type} [Field F] [NumberField F] [Algebra Base F] [Fintype State] [DecidableEq State],
      complexBallApproximation F →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * (μ idx : ℝ)^e →
      ∀ (height : ℝ), precision ((a+α)/2) (μ idx) (Δ idx) / 3 ≤ height →
      ∀ (t : ℕ), (t : ℝ) ≤ (auxU k (μ idx) : ℝ)^100 →
      ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ) {h rows sizeN window d u : ℕ} {τ : F →ₐ[ℚ] ℂ} {W : ℝ}
        (ops : (Fin (rows*window) × Bool) → Matrix State State F)
        (out : Word I J r → Matrix (sliceEndpoint h rows sizeN window) State F)
        (input : Matrix State (sliceEndpoint h rows sizeN window) F)
        (w : (Fin (rows*window) → Fin 2) ≃ sliceWords rows window)
        (data : Fin d ≃ sliceData h rows sizeN window)
        (G : GridInput τ (sliceK ops word (directionEndpoint r out) input ∘ Q484.Upper.gridIndex w data) u W),
      rows * window ≤ auxU k (μ idx) → W ≤ (μ idx : ℝ) * smoothR (μ idx)^c →
      let D := G.G
      let A := sliceMatrix ops word (directionEndpoint r out) input
      ∃ d : 𝓞 F, d ∈ D ∧ d ≠ 0 ∧
      let z := algebraMap (𝓞 F) F d
      let mult := z ^ t
      let den := fun _ : ↥(primesOverFinset place (𝓞 F)) => (p : 𝓞 F)^n
      let exp := fun v : Ideal (𝓞 F) => place.ramificationIdx' v * n
      (∀ v, den v ∈ v.val ^ exp v.val) ∧
      (∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
        (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height) ∧
      mult ≠ 0 ∧
      (∀ q : ℕ, q ≤ Q → discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) exp) +
        (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ)) ∧
      (∀ v, ‖algebraMap F (receiveField F p place v) z‖ ≤ 1) ∧
      (∃ b : 𝓞 F, (1 : F) * z = algebraMap (𝓞 F) F b) ∧
      (∀ m : Ideal (𝓞 F), ∀ i j, (z • A) i j ∈ Q484.Upper.nodeRing F m) ∧
      (∀ (i : Fin t → sliceWords rows window × sliceEndpoint h rows sizeN window) (j : Fin t → sliceEndpoint h rows sizeN window), mult⁻¹ * pathTensor (z • A) i j = pathTensor A i j) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 3 * (2 : ℝ) ^
        discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
  filter_upwards [eventual_grid_multiplier p place paper hα ha k e B c] with idx hsel
  obtain ⟨n, hn⟩ := hsel
  intro Q
  refine ⟨n, ?_⟩
  intro F State _ _ _ _ _ fw hfield height hh t ht I J _ _ r h rows sizeN window d u τ W
    ops out input w data G hs hw D A
  obtain ⟨b,hb,hb₀,hden,hheight,hmult,hc,hint,hpath,harch⟩ :=
    hn fw hfield height hh t ht ops (directionEndpoint r out) input w data G hs hw
  refine ⟨b,hb,hb₀,?_⟩
  intro z mult den exp
  refine ⟨hden,hheight,hmult,?_,?_,⟨b,one_mul _⟩,hint,hpath,harch⟩
  · intro q hq
    change discCost (enlargedIdeal Q (primesOverFinset place (𝓞 F)) exp) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(Q : ℝ) at hc
    rw [enlargedIdeal_discCost _ _ _ (receive_places_ne_bot F place)] at hc ⊢
    linarith only [hc, (Nat.cast_le.mpr hq : (q : ℝ) ≤ Q)]
  · intro v
    exact (receive_localRing F p place v z).mpr (Q484.Upper.nodeRing_mem F v.val b)

#print axioms eventual_chosen_grid_multiplier
end Q484.HeightGrid

