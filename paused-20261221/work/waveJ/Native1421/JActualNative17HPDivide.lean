import JActualNative17HPFactor
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.Signed

theorem hpSeries_divide {K : Type} [NormedField K] [IsUltrametricDist K]
    (s σ U V : PowerSeries K) (hs : s = X * U) (hσ : σ = X * V)
    (hU : constantCoeff U = 1) (hV : constantCoeff V = 1)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ n, ‖coeff n U‖ ≤ B^n)
    (hv : ∀ n, ‖coeff n V‖ ≤ B^n) :
    ∃ W : PowerSeries K, W * σ = s ∧
      (∀ W' : PowerSeries K, W' * σ = s → W' = W) ∧
      constantCoeff W = 1 ∧ (∀ n, ‖coeff n W‖ ≤ B^n) ∧
      (∀ n, ‖coeff n W⁻¹‖ ≤ B^n) := by
  have hv₀ : constantCoeff V ≠ 0 := hV.trans_ne one_ne_zero
  have hv₁ : constantCoeff V⁻¹ = 1 := by simp [PowerSeries.constantCoeff_inv,hV]
  have hne : V ≠ 0 := by
    intro hz
    exact hv₀ (by rw [hz,map_zero])
  have hσne : σ ≠ 0 := by
    rw [hσ]
    exact mul_ne_zero PowerSeries.X_ne_zero hne
  have hw : U * V⁻¹ * σ = s := by
    rw [hσ,hs]
    calc
      U * V⁻¹ * (X * V) = X * U * (V⁻¹ * V) := by ring
      _ = X * U := by rw [PowerSeries.inv_mul_cancel V hv₀,mul_one]
  have hi := hSeries_inv_bound hV hv hB
  exact ⟨U * V⁻¹,hw,fun W' he => mul_right_cancel₀ hσne (he.trans hw.symm),
    (hpSeries_factor U V⁻¹ hU hv₁).1,hpSeries_factor_bound U V⁻¹ hU hv₁ hB hu hi⟩

#print axioms hpSeries_divide
end Q484.Native1421
