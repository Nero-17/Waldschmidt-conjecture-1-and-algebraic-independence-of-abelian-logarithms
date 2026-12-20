import Q484.MixedSlots.ThreeGridZeroBadClearN7
import Q484.MixedSlots.ThreeGridZeroIntegerNormN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField Classical
theorem threeGridZeroBadScaleN7 (p : ℕ) [Fact p.Prime]
    {E : Type} [NormedField E] [NormedAlgebra ℚ_[p] E]
    (den D : ℕ) (hd : 0 < den) (R H : ℝ)
    (price : Real.log (den:ℝ) + D * Real.log (max 1 R) ≤ H * Real.log 2) :
    Real.log (den:ℝ) ≤ H * Real.log 2 ∧
    (max 1 R)^D ≤ (2:ℝ)^H * ‖(den : E)‖ := by
  have hr : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  have pos : 0 < (den:ℝ) := by exact_mod_cast hd
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg D)
    (Real.log_nonneg (le_max_left _ _)))).trans price,?_⟩
  have h : (den:ℝ) * (max 1 R)^D ≤ (2:ℝ)^H := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul pos.ne' (pow_pos hr D).ne', Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact price
  have hden : 1 ≤ (den:ℝ) * ‖(den:E)‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] E),norm_algebraMap,norm_one,mul_one]
    exact threeGridPadicIntegerN7 p den hd
  calc
    _ = (max 1 R)^D * 1 := (mul_one _).symm
    _ ≤ (max 1 R)^D * ((den:ℝ) * ‖(den:E)‖) :=
      mul_le_mul_of_nonneg_left hden (pow_nonneg hr.le D)
    _ = ((den:ℝ) * (max 1 R)^D) * ‖(den:E)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem threeGridZeroBadScaleClearN7 {K V I Ω S : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] {E : S → Type} [∀ v, NormedField (E v)]
    [∀ v, IsUltrametricDist (E v)] [∀ v, NormedAlgebra ℚ_[p] (E v)]
    (embed : ∀ v, K →+* E v) (point : ∀ v, V → E v) (perm : S → Equiv.Perm I)
    (raw : Ω → Matrix I I (MvPolynomial V K)) (n N deg : ℕ) (hn : 0 < n) (hN : 0 < N)
    {R H : ℝ} {D : ℕ} (hx : ∀ v a, ‖point v a‖ ≤ R)
    (clear : ∀ u i j m, IdealClears (Ideal.span {((n*(12*N^4)^deg:ℕ) : 𝓞 K)}) ((raw u i j).coeff m))
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ D)
    (price : Real.log ((n*(12*N^4)^deg:ℕ):ℝ) + D * Real.log (max 1 R) ≤ H * Real.log 2) :
    ∀ v u i j, ‖(((waveShear (perm v) (raw u)).map (MvPolynomial.map (embed v))).map
      (eval (point v))) i j‖ ≤ (2 : ℝ)^H := by
  have hp : 0 < n*(12*N^4)^deg := by positivity
  exact threeGridZeroBadClearN7 embed point perm raw _ hp hx clear hd
    (fun v => (threeGridZeroBadScaleN7 (E:=E v) p _ D hp R H price).2)
#print axioms threeGridZeroBadScaleN7
#print axioms threeGridZeroBadScaleClearN7
end Q484.Crystal.NeroFirstCopy
