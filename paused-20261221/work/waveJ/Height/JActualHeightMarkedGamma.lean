import JActualHeightMarkedSamples
import JActualHeightGammaSamples
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance markedGammaPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem actualMarkedGamma (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T) :
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    ∃ V : ℚ_[p.val] → bernardiFibre W p, Tendsto V (𝓝 0) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 0, log (V a) = a) ∧
      ∀ {I : Type} [Finite I] [LinearOrder I] (n₀ : ℕ)
        (x : ℚ_[p.val]) (v l : I → Fin 2 → ℚ_[p.val]) (χ : I → ℚ_[p.val])
        (Z g : I → I → ℚ_[p.val]) (S : Matrix (Fin 2) (Fin 2) ℚ_[p.val])
        (r : ℝ), 0 < r → ∀ U ∈ 𝓝 (0 : bernardiFibre W p),
        ∀ᶠ m : ℕ in atTop, let a := (p.val : ℚ_[p.val]) ^ m;
          (∀ i, let P := V (a * v i 0) + V (a * (-(n₀ * x * l i 0)));
                P ∈ U ∧ log P = a * v i 0 - n₀ * (a * x) * l i 0 ∧ ‖log P‖ < r) ∧
          ‖a * x‖ < r ∧
          (∀ i b, ‖a * v i b - n₀ * (a * x) * l i b‖ < r) ∧
          (∀ i j, i ≤ j → ‖a * Z i j - χ j * (a * v i 0) +
            l j 0 * (a * v i 1) - n₀ * (a * x) * g i j‖ < r) ∧
          (∀ i j, ‖a * S i j‖ < r) := by
  letI := rankProjectiveTopology W p
  intro log
  obtain ⟨V,cv,inv,sample⟩ := actualMarkedSamples W p hW d
  refine ⟨V,cv,inv,?_⟩
  intro I _ _ n₀ x v l χ Z g S r hr U hU
  have hs := sample (fun i => v i 0) (fun i => -(n₀ * x * l i 0)) U hU
  filter_upwards [hs, actualGammaSamples n₀ x v l χ Z g S r hr] with m hm hsmall
  refine ⟨?_,hsmall⟩
  intro i P
  have eq : log P = (p.val : ℚ_[p.val])^m * v i 0 -
      n₀ * ((p.val : ℚ_[p.val])^m * x) * l i 0 := (hm i).2.trans (by ring)
  exact ⟨(hm i).1,eq,by rw [eq]; exact hsmall.2.1 i 0⟩
end Q484.Height

