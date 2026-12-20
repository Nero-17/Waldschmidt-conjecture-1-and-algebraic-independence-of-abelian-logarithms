import Q484.Local.EnvelopeIdeal
import Q484.Upper.EncodedIdeal
namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Upper NumberField
open scoped NumberField

theorem guardSampleIdeal {K : Type} [Field K] [NumberField K]
    {U V : K → Prop} {H B : ℝ} (hU : jointEnvelope U H) (hV : jointEnvelope V B)
    (r : ℕ) :
    ∃ (D E : Ideal (𝓞 K)) (n : ℕ), 0 < n ∧ (n : 𝓞 K) ∈ D * E^r ∧
      (∀ x, U x → IdealClears D x) ∧ (∀ x, V x → IdealClears E x) ∧
      normalizedLogNorm (D * E^r) ≤ H + r*B ∧
      (n:ℝ) ≤ Real.exp ((H + r*B) * Module.finrank ℚ K) := by
  obtain ⟨D,hD,hd,hc⟩ := hU.ideal
  obtain ⟨E,hE,he,ha⟩ := hV.ideal
  have he' : E^r ≠ ⊥ := pow_ne_zero _ hE
  have hne : D * E^r ≠ ⊥ := mul_ne_zero hD he'
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
  have hcst : normalizedLogNorm (D * E^r) ≤ H + r*B := by
    rw [encodedIdealNorm D _ hD he']
    have hp : normalizedLogNorm (E^r) = (r:ℝ)*normalizedLogNorm E := by
      unfold normalizedLogNorm
      rw [map_pow,Nat.cast_pow,Real.log_pow]
      ring
    rw [hp]
    exact add_le_add hd (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  refine ⟨D,E,Ideal.absNorm (D * E^r),hn,Ideal.absNorm_mem _,hc,ha,hcst,?_⟩
  have hf : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp
  exact (div_le_iff₀ hf).mp hcst
#print axioms guardSampleIdeal
end Q484.HeightGrid
