import Q484.SignedFull.DirectFinalJetExtra
import Q484.SignedFull.DirectFinalJetConvMass
import Q484.SignedFull.DirectFinalJetScalarBound
import Q484.SignedFull.DirectFinalJetTorusWeightMass

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid MvPowerSeries
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
variable {I T S V F : Type} [Field F] [CharZero F] {n J : ℕ}
    (σ : F →ₐ[ℚ] ℂ)

theorem finalScalarSeries_arch (e : Fin n ≃ Col I T) (x : ℂ) (r : ℕ) (d : Fin n →₀ ℕ) :
    ‖coeff d (finalScalarSeries e x r)‖ ≤ (1+‖x‖)^r := by
  classical
  unfold finalScalarSeries
  induction r generalizing d with
  | zero =>
    rw [pow_zero,pow_zero,coeff_one]
    split <;> simp
  | succ r ih =>
    rw [pow_succ',add_mul,map_add,coeff_C_mul,pow_succ',add_mul,one_mul,add_comm ((1+‖x‖)^r)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih d) (norm_nonneg _)
    · by_cases h : ∃ v, Finsupp.single (e.symm .scalar) 1 + v = d
      · obtain ⟨v,rfl⟩ := h
        rw [jetShift_coeff_X_mul]
        exact ih v
      · rw [jetShift_coeff_X_mul_out _ _ _ (not_exists.mp h),norm_zero]
        positivity

theorem finalScalarPolynomial_mass (V : Type) (e : Fin n ≃ Col I T) (x : F) (r : ℕ)
    (d : Fin n →₀ ℕ) :
    nodeMass σ 1 (finalScalarPolynomial V e x r d) ≤ (1+‖σ x‖)^r := by
  unfold finalScalarPolynomial
  refine (gridNodeConst σ _).trans ?_
  change ‖σ.toRingHom (coeff d (finalScalarSeries e x r))‖ ≤ _
  rw [← MvPowerSeries.coeff_map]
  simpa [finalScalarSeries] using finalScalarSeries_arch e (σ x) r d

theorem finalJetExtra_mass (e : Fin n ≃ Col I T) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → MvPolynomial V F) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J)
    {B : ℝ} (ht : ∀ i, (∑ t, i t) ≤ J → nodeMass σ 1 (tor i) ≤ B) :
    nodeMass σ 1 (finalJetExtra e x r tor k) ≤ ((J:ℝ)+1)^n * (1+‖σ x‖)^r * B := by
  unfold finalJetExtra
  refine jetConvolution_nodeMass σ 1 _ _ (J := J) (fun t => ?_) (fun i _ =>
    finalScalarPolynomial_mass σ V e x r _) (fun i hi => ht i ?_)
  · exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hk
  · exact (Finset.sum_le_sum fun t _ => hi t).trans hk

variable [Fintype T] [DecidableEq (Col I T)]
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : T → I)
    (χ q₀ : I → MvPolynomial (FinalParam I T S) F)
    (e : Fin n ≃ Col I T) (a : T → ℤ)

theorem finalJetExtra_torus_mass {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ i, nodeMass σ 1 (χ i) ≤ H) (hq : ∀ i, nodeMass σ 1 (q₀ i) ≤ H)
    (ρ : T → Fˣ) (x : F) (r : ℕ) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    nodeMass σ 1 (finalJetExtra e x r
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ) k) ≤
      ((J:ℝ)+1)^n * (1+‖σ x‖)^r *
        (‖σ (∏ t, (ρ t : F)^a t)‖ * max 1 ((∑ t, |(a t : ℝ)|)*(2*(1+(n₀:ℝ)+H)))^J) :=
  finalJetExtra_mass σ e x r _ k hk fun i hi =>
    finalJetTorusPolynomial_mass σ curve u₀ n₀ row col χ q₀ e a hH hχ hq ρ i hi

#print axioms finalJetExtra_torus_mass
end Q484.Signed.Direct
