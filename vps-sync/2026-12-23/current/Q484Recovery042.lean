import JActualHeightMarkedPointGamma
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance recovery042_prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem recovery042_short_gamma (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T)
    {I : Type} [Finite I] [LinearOrder I]
    (ζ : ℚ_[p.val] → ℚ_[p.val]) (P : I → bernardiFibre W p)
    (hP : ∀ i, P i ≠ 0) :
    let X := fun A => bernardiActualX W p.val A + (W.b₂ : ℚ_[p.val]) / 12
    let Y := fun A => 2 * bernardiActualY W p.val A +
      (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val A + (W.a₃ : ℚ_[p.val])
    let s := fun A => -2 * X A / Y A
    (∀ i, X (P i) ≠ 0) → (∀ i, Y (P i) ≠ 0) →
    (∀ i, s (P i) ≠ 0 ∧ s (P i) * Y (P i) = -2 * X (P i) ∧
      1 / s (P i) = Y (P i) / (-2 * X (P i))) ∧
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    let q := fun i => log (P i)
    let χ := fun i => ζ (q i)
    let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i)]
    (∀ i, l i 1 - χ i = -1 / s (P i) ∧ (l i 1 - χ i) * s (P i) = -1) ∧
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
  intro X Y s hX hY
  have hs (i : I) : s (P i) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (hX i)) (hY i)
  refine ⟨fun i => ⟨hs i, div_mul_cancel₀ _ (hY i), ?_⟩, ?_⟩
  · unfold s
    rw [one_div,inv_div]
  exact actualMarkedPointGamma W p hW d s ζ (fun i : I => ⟨P i,hP i,hs i⟩)
#print axioms recovery042_short_gamma
end Q484.Height
