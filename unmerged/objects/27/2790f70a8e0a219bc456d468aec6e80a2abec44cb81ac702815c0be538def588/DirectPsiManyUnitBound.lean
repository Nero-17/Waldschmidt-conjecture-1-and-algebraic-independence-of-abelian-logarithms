import Q484.SignedFull.DirectPsiRawSum
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid
theorem psiManyUnitBound {I F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (S : I → PowerSeries F) (p : ℕ) [hp : Fact p.Prime]
    (hs : ∀ i : I, UnitBound ((p:ℝ)^3) (PowerSeries.map σ (S i))) :
    ∀ (i : I) (s : Bool), UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if s then S i else (S i)⁻¹)) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  intro i s
  have hbound := (hs i).mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (show 3 ≤ 5 by decide))
  have h0 : PowerSeries.constantCoeff (S i) ≠ 0 := by
    intro h
    have hu := (hs i).1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff,h,map_zero] at hu
    exact zero_ne_one hu
  cases s
  · apply hbound.of_mul_eq_one (one_le_pow₀ hp1)
    change PowerSeries.map σ (S i) * PowerSeries.map σ (S i)⁻¹ = 1
    rw [← map_mul,PowerSeries.mul_inv_cancel _ h0,map_one]
  · exact hbound

end Q484.Signed.Direct
