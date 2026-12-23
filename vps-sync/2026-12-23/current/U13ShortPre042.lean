import JActualHeightMarkedPointGamma
namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5400
local instance u13Pre042Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem u13_short_pre042 (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T)
    {I : Type} [Finite I] [LinearOrder I]
    (ζ : ℚ_[p.val] → ℚ_[p.val]) (P : I → bernardiFibre W p)
    (hP : ∀ i, P i ≠ 0) :
    let X := fun A => bernardiActualX W p.val A + (W.b₂ : ℚ_[p.val]) / 12
    let Y := fun A => 2 * bernardiActualY W p.val A +
      (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val A + (W.a₃ : ℚ_[p.val])
    let s := fun A => -2 * X A / Y A
    (∀ i, X (P i) ≠ 0) → (∀ i, Y (P i) ≠ 0) →
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    let q := fun i => log (P i)
    let χ := fun i => ζ (q i)
    let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i)]
    (∀ i, s (P i) ≠ 0 ∧ Y (P i) * s (P i) = -2 * X (P i) ∧
      l i 1 - χ i = -1 / s (P i) ∧ (l i 1 - χ i) * (2 * X (P i)) = Y (P i)) ∧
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
          (∀ i j, ‖a * S i j‖ < r) ∧
          (∀ i, ‖a * Z i i - χ i * (a * v i 0) + q i * (a * v i 1) -
            n₀ * (a * x) * g i i‖ < r) := by
  intro X Y s hX hY
  letI := rankProjectiveTopology W p
  intro log q χ l
  have hs (i : I) : s (P i) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (hX i)) (hY i)
  obtain ⟨hb,V,cv,inv,sample⟩ :=
    actualMarkedPointGamma W p hW d s ζ (fun i : I => ⟨P i,hP i,hs i⟩)
  constructor
  · intro i
    have hy : Y (P i) * s (P i) = -2 * X (P i) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (hY i)
    refine ⟨hs i,hy,(hb i).1,?_⟩
    have hbs : (l i 1 - χ i) * s (P i) = -1 := (hb i).2
    calc
      _ = -(Y (P i) * ((l i 1 - χ i) * s (P i))) := by
        rw [show 2 * X (P i) = -(Y (P i) * s (P i)) by rw [hy]; ring]
        ring
      _ = _ := by rw [hbs]; ring
  refine ⟨V,cv,inv,?_⟩
  intro n₀ x v Z g S r hr U hU
  obtain ⟨M,hM⟩ := sample n₀ x v Z g S r hr U hU
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨hA,hx,hv,hZ,hS⟩ := hM m hm
  exact ⟨hA,hx,hv,hZ,hS,fun i => hZ i i le_rfl⟩
end Q484.Height
