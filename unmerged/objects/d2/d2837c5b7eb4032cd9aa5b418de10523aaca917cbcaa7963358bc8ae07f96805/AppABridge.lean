import Q484.Unnumbered.AppA
import Q484.Unnumbered.AppAApprox
import Q484.Unnumbered.AppAPi

namespace Q484.Tensor

open Q484.Stopping

theorem sepPiApproximants (M : ℕ) :
    ∃ q : ℚ, M < q.den ∧ |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2 :=
  sepApproxLarge sepPiSquared M

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

private theorem sepExpand (F : (κ → ℤ) →ₗ[ℤ] ℤ) (Y : κ → ℤ) :
    (∑ i, (F (Pi.single i 1) : ℂ) * Y i) = (F Y : ℂ) := by
  have hr : ∑ i, Y i • (Pi.single i (1 : ℤ) : κ → ℤ) = Y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 2 [← hr]
  rw [map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Int.cast_mul,mul_comm]

/-- On every small integer annihilator, the three coefficients vanish
separately as soon as the sample lies sufficiently close to the span. -/
theorem sepDistance (a : Fin n → κ → ℤ) (U V W : κ → ℤ)
    (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (R : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcost : Fintype.card κ * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)))
    (s : Fin n → ℂ)
    (hd : ∀ i, ‖(U i : ℂ)*(2*Real.pi*Complex.I)^2 + V i*(2*Real.pi*Complex.I) +
      W i - ∑ j, s j * (a j i : ℂ)‖ ≤ δ)
    (F : (κ → ℤ) →ₗ[ℤ] ℤ) (hF : ∀ j, F (a j) = 0)
    (hb : ∀ i, |F (Pi.single i 1)| ≤ (R : ℤ))
    (hu : 2 * |F U| < (q.den : ℤ)) :
    F U = 0 ∧ F V = 0 ∧ F W = 0 := by
  apply sepApproxComplex q _ _ _ hq hu
  let f := fun i => (F (Pi.single i 1) : ℂ)
  let t : ℂ := 2*Real.pi*Complex.I
  have hzero : ∑ i, f i * (∑ j, s j * (a j i : ℂ)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (f _) (s j),← Finset.mul_sum]
    rw [show ∑ i, f i * (a j i : ℂ) = _ from sepExpand F (a j),hF]
    simp
  have eq : ∑ i, f i * ((U i : ℂ)*t^2 + V i*t + W i - ∑ j, s j*(a j i : ℂ)) =
      (F U : ℂ)*t^2 + F V*t + F W := by
    simp only [mul_sub,Finset.sum_sub_distrib,hzero,sub_zero,mul_add,Finset.sum_add_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul]
    unfold f
    rw [sepExpand,sepExpand,sepExpand]
  change ‖(F U : ℂ)*t^2 + F V*t + F W‖ < _
  rw [← eq]
  apply lt_of_le_of_lt _ hcost
  apply (norm_sum_le _ _).trans
  rw [mul_assoc]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => by
      have hf : ‖f i‖ ≤ (R : ℝ) := by
        unfold f
        rw [Complex.norm_intCast]
        exact_mod_cast hb i
      exact (norm_mul_le (f i) _).trans (mul_le_mul hf (hd i) (norm_nonneg _) (by positivity))))

end Q484.Tensor
