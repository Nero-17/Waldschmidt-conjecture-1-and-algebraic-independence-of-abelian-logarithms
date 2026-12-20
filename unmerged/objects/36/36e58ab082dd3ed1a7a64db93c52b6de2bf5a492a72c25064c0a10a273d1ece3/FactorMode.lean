import Q484.QuantFull.SourceApproxJet

namespace Q484.Height.ComplexFactor
open Q484.CompareFull Q484.QuantTheta
open scoped Matrix
noncomputable section
variable {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)

def modeTau : ℂ := 2 * Real.pi * Complex.I

def modeCoeff (j : Fin d) : ℂ :=
  ∑ i, modeTau * (-(w.val i : ℂ)) * M⁻¹ i j

def modeCost : ℝ := ∑ j, ∑ i, ‖modeTau‖ * ‖M⁻¹ i j‖

theorem modeCoeff_bound (j : Fin d) :
    ‖modeCoeff M w j‖ ≤ m * modeCost M := by
  have he (i : Fin d) : ‖(w.val i : ℂ)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |w.val i| ≤ (m : ℤ) by
      rw [← Int.natCast_natAbs]
      exact_mod_cast w.property i)
  have hs : (∑ i, ‖modeTau‖ * ‖M⁻¹ i j‖) ≤ modeCost M :=
    Finset.single_le_sum (f := fun k => ∑ i, ‖modeTau‖ * ‖M⁻¹ i k‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m))
  rw [Finset.mul_sum]
  unfold modeCoeff
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_neg, mul_left_comm (m : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)) (norm_nonneg _)

theorem modeCoeff_apply (hM : IsUnit M.det) (y : Fin d → ℂ) :
    sourceModeLinear w y = ∑ j, modeCoeff M w j * (M *ᵥ y) j := by
  have e : M⁻¹ *ᵥ (M *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  conv_lhs => rw [← e, sourceModeLinear_apply]
  simp only [modeCoeff, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, modeTau]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem modeCoeff_column (hM : IsUnit M.det) (k : Fin d) :
    (∑ j, modeCoeff M w j * M j k) = modeTau * (-(w.val k : ℂ)) := by
  have e := modeCoeff_apply M w hM (Pi.single k 1)
  simpa [sourceModeLinear_apply, Matrix.mulVec, dotProduct, Pi.single_apply, modeTau]
    using e.symm

theorem modeCoeff_torus (hM : IsUnit M.det) (k : Fin d)
    (hk : ∀ j, M j k = if j = k then modeTau else 0) :
    modeCoeff M w k = ((-w.val k : ℤ) : ℂ) := by
  have e := modeCoeff_column M w hM k
  simp only [hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have hn : modeTau ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Int.cast_neg]
  exact mul_right_cancel₀ hn (e.trans (mul_comm _ _))

theorem modeCoeff_period (hM : IsUnit M.det) (a b k : Fin d) (ω η : ℂ)
    (hk : ∀ j, M j k = (if j = a then ω else 0) + (if j = b then η else 0)) :
    Complex.exp (modeCoeff M w a * ω + modeCoeff M w b * η) = 1 := by
  have e := modeCoeff_column M w hM k
  simp only [hk, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [e]
  exact Complex.exp_eq_one_iff.mpr ⟨-w.val k, by rw [Int.cast_neg, mul_comm]; rfl⟩

end
end Q484.Height.ComplexFactor

