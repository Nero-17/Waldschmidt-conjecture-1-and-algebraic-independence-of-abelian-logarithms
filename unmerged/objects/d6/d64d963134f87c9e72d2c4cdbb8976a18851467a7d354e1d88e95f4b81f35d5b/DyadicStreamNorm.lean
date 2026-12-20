import Q484.SingleCrystal.DyadicStreamClear
import Q484.Smooth.Principal
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.Tensor NumberField MvPolynomial Q484.Division Q484.Smooth
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
theorem streamSliceNorm (D : Ideal (𝓞 F)) (hd : D ≠ ⊥) (bits p n : ℕ) :
    let A := Ideal.span {(↑((2:ℕ)^bits) : 𝓞 F)}
    let G := A * ((A^2 * D^p)^n * A)
    G ≠ ⊥ ∧ Real.logb 2 (Ideal.absNorm G : ℝ) / (Module.finrank ℚ F : ℝ) =
      2 * (bits:ℝ) + (n:ℝ) * (2 * bits + p * (normalizedLogNorm D / Real.log 2)) := by
  intro A G
  have ha : A ≠ 0 := natCast_span_ne_bot (by positivity)
  have hd' : D ≠ 0 := hd
  have hadd (U V : Ideal (𝓞 F)) (hu : U ≠ 0) (hv : V ≠ 0) :
      normalizedLogNorm (U*V) = normalizedLogNorm U + normalizedLogNorm V := by
    have u : (Ideal.absNorm U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hu)
    have v : (Ideal.absNorm V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hv)
    rw [normalizedLogNorm, map_mul, Nat.cast_mul, Real.log_mul u v, add_div]
    rfl
  have hpow (U : Ideal (𝓞 F)) (r : ℕ) : normalizedLogNorm (U^r) = (r:ℝ)*normalizedLogNorm U := by
    rw [normalizedLogNorm, map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
    rfl
  have hw : A^2 * D^p ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd')
  have hh := mul_ne_zero (pow_ne_zero n hw) ha
  refine ⟨mul_ne_zero ha hh,?_⟩
  change Real.log (Ideal.absNorm G : ℝ) / Real.log 2 / _ = _
  rw [div_right_comm]
  change normalizedLogNorm G / _ = _
  have hA : normalizedLogNorm A = bits * Real.log 2 := by
    unfold A
    rw [normalizedLogNorm_natCast, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  unfold G
  rw [hadd _ _ ha hh, hadd _ _ (pow_ne_zero n hw) ha, hpow, hadd _ _ (pow_ne_zero _ ha) (pow_ne_zero _ hd'), hpow, hpow, hA]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  push_cast
  field_simp
  <;> ring

#print axioms streamSliceNorm
end Q484.SingleCrystal
