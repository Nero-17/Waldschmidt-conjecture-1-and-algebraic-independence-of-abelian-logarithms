import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.QuantTheta
open NumberField Q484.Local Q484.AddChange MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
variable {F σ Ω : Type} [Field F] [NumberField F]

theorem dyadicTowerI (τ : F →ₐ[ℚ] ℂ) {im : F} (him : τ im = Complex.I) : im^2 = -1 := by
  change τ.toRingHom im = Complex.I at him
  apply τ.toRingHom.injective
  rw [map_pow, him, Complex.I_sq, map_neg, map_one]

theorem dyadicTowerFinite (v : FinitePlace F) (bits : ℕ) {im z : F} (him : im^2 = -1)
    (hz : ∃ l t : ℤ, (2:F)^bits * z = (l:F) + (t:F) * im) :
    v z ≤ (v ((2:F)^bits))⁻¹ := by
  obtain ⟨l,t,he⟩ := hz
  have hi : v im ≤ 1 := by
    have hv : (v im)^2 = 1 := by rw [← map_pow, him]; exact (v.val.map_neg 1).trans (map_one v)
    nlinarith
  have hint (a : ℤ) : v (a : F) ≤ 1 :=
    (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_intCast_le_one
      (by simp) (map_one v) (fun x => v.val.map_neg x)
  have hp : 0 < v ((2:F)^bits) := v.val.pos (pow_ne_zero bits (by norm_num : (2:F) ≠ 0))
  rw [← one_div, le_div_iff₀ hp, mul_comm, ← map_mul, he]
  refine (map_add_le_max v _ _).trans (max_le (hint _) ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.val.nonneg _) hi).trans (hint _)

theorem dyadicTowerArch (q : MvPolynomial σ F) (τ : F →+* ℂ) {H : ℝ}
    (hlog : Real.log (1 + ∑ a ∈ q.support, ‖τ (q.coeff a)‖) ≤ H) (a : σ →₀ ℕ) :
    ‖τ (q.coeff a)‖ ≤ Real.exp H := by
  by_cases ha : a ∈ q.support
  · have h := (Real.log_le_iff_le_exp (by positivity :
      0 < 1 + ∑ b ∈ q.support, ‖τ (q.coeff b)‖)).mp hlog
    exact (Finset.single_le_sum (f := fun b => ‖τ (q.coeff b)‖)
      (fun _ _ => norm_nonneg _) ha).trans ((le_add_of_nonneg_left zero_le_one).trans h)
  · rw [notMem_support_iff.mp ha, map_zero, norm_zero]
    exact (Real.exp_pos _).le

theorem dyadicTowerHeight (q : Ω → MvPolynomial σ F) (bits : ℕ) (im : F) (him : im^2 = -1)
    {H : ℝ} (hbits : (bits:ℝ) ≤ H) (hdeg : ∀ u, ((q u).totalDegree:ℝ) ≤ H)
    (hgauss : ∀ u a, ∃ l t : ℤ, (2:F)^bits * (q u).coeff a = (l:F) + (t:F) * im)
    (hlog : ∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ H) :
    (∀ u, (q u).totalDegree ≤ ⌊H⌋₊) ∧
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) (2*H) ∧
    (∀ (τ : F →+* ℂ) u a, ‖τ ((q u).coeff a)‖ ≤ Real.exp (2*H)) ∧
    (∀ (v : FinitePlace F) u a, v ((q u).coeff a) ≤ (v ((2:F)^bits))⁻¹) := by
  have hH := (Nat.cast_nonneg bits).trans hbits
  refine ⟨fun u => Nat.le_floor (hdeg u), ?_,
    fun τ u a => (dyadicTowerArch (q u) τ (hlog u τ) a).trans
      (Real.exp_le_exp.mpr (by linarith)),
    fun v u a => dyadicTowerFinite v bits him (hgauss u a)⟩
  refine ⟨fun v => Real.log ((v (↑((2:ℕ)^bits) : F))⁻¹), fun _ => H,
    integerLog_nonneg (2^bits), fun _ => hH, ?_, ?_, ?_⟩
  · rintro v _ ⟨u,a,rfl⟩
    have hp : 0 < v ((2:F)^bits) := v.val.pos (pow_ne_zero bits (by norm_num : (2:F) ≠ 0))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_log (inv_pos.mpr hp)]
    exact dyadicTowerFinite v bits him (hgauss u a)
  · rintro v _ ⟨u,a,rfl⟩
    exact dyadicTowerArch (q u) v.embedding (hlog u v.embedding) a
  · intro s
    rw [coefficientCost, ← Finset.sum_mul, infinite_weight_normalized, one_mul, two_mul]
    refine add_le_add ((integerCost_le (2^bits) (by positivity) s).trans ?_) le_rfl
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])).trans hbits

#print axioms dyadicTowerHeight
end Q484.QuantTheta



