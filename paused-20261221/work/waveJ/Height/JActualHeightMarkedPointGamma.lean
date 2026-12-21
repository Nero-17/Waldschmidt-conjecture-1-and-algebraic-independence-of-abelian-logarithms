import JActualHeightMarkedGamma
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance markedPointGammaPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem actualMarkedPointGamma (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T)
    {I : Type} [Finite I] [LinearOrder I]
    (s : bernardiFibre W p → ℚ_[p.val]) (ζ : ℚ_[p.val] → ℚ_[p.val])
    (P : I → {A : bernardiFibre W p // A ≠ 0 ∧ s A ≠ 0}) :
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    let q := fun i => log (P i).val
    let χ := fun i => ζ (q i)
    let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i).val]
    (∀ i, l i 1 - χ i = -1 / s (P i).val ∧ (l i 1 - χ i) * s (P i).val = -1) ∧
    ∃ V : ℚ_[p.val] → bernardiFibre W p, Tendsto V (𝓝 0) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 0, log (V a) = a) ∧
      ∀ (n₀ : ℕ) (x : ℚ_[p.val]) (v : I → Fin 2 → ℚ_[p.val])
        (Z g : I → I → ℚ_[p.val]) (S : Matrix (Fin 2) (Fin 2) ℚ_[p.val])
        (r : ℝ), 0 < r → ∀ U ∈ 𝓝 (0 : bernardiFibre W p),
        ∃ M : ℕ, ∀ m ≥ M, let a := (p.val : ℚ_[p.val]) ^ m;
          (∀ i, let A := V (a * v i 0) + V (a * (-(n₀ * x * l i 0)));
                A ∈ U ∧ log A = a * v i 0 - n₀ * (a * x) * l i 0 ∧ ‖log A‖ < r) ∧
          ‖a * x‖ < r ∧
          (∀ i b, ‖a * v i b - n₀ * (a * x) * l i b‖ < r) ∧
          (∀ i j, i ≤ j → ‖a * Z i j - χ j * (a * v i 0) +
            l j 0 * (a * v i 1) - n₀ * (a * x) * g i j‖ < r) ∧
          (∀ i j, ‖a * S i j‖ < r) := by
  letI := rankProjectiveTopology W p
  intro log q χ l
  constructor
  · intro i
    have e : l i 1 - χ i = -1 / s (P i).val := by
      change χ i - 1 / s (P i).val - χ i = _
      ring
    exact ⟨e, by rw [e, div_mul_cancel₀ _ (P i).property.2]⟩
  obtain ⟨V,cv,inv,sample⟩ := actualMarkedGamma W p hW d
  refine ⟨V,cv,inv,?_⟩
  intro n₀ x v Z g S r hr U hU
  exact eventually_atTop.1 (sample n₀ x v l χ Z g S r hr U hU)
end Q484.Height
