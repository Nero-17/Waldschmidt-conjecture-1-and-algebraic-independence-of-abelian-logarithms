import Q484.HeightFull.ChosenGridPower
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter Matrix
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxHeartbeats 1600000
theorem chosenGridPowerScaled {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D : ℕ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) (s : ℂ) (hs : s ≠ 0) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (n : ℂ) (hn : n ≠ 0),
    let M := s • ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ),
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      (∀ j : Fin (2*r) → Fin d, ‖σ (eval (fun i => gridNode F (x i))
        (coefficients row col r f a F (e ∘ j)))‖ ≤ (m:ℝ)^b) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)^b) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)^b) := by
  obtain ⟨b,hb⟩ := chosenGridPower e row col r f a D Ω U hτ hU
  refine ⟨b+1, ?_⟩
  filter_upwards [hb,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (max ‖s‖ ‖s⁻¹‖))] with m hm h1 hbound
  intro L hl hL x n hn M F _ _ σ
  obtain ⟨V,he,hq,hM,hV⟩ := hm L hl hL x n hn σ
  have h1' : (1:ℝ) ≤ m := by exact_mod_cast h1
  have bound (u v : ℂ) (hu : ‖u‖ ≤ (m:ℝ)) (hv : ‖v‖ ≤ (m:ℝ)^b) :
      ‖u • v‖ ≤ (m:ℝ)^(b+1) := by
    rw [norm_smul,pow_succ']
    exact mul_le_mul hu hv (norm_nonneg _) (by positivity)
  refine ⟨s⁻¹ • V,?_,fun j => (hq j).trans (pow_le_pow_right₀ h1' (Nat.le_succ b)),
    fun i j => bound s _ ((le_max_left _ _).trans hbound) (hM i j),
    fun i j => bound s⁻¹ _ ((le_max_right _ _).trans hbound) (hV i j)⟩
  unfold M
  rw [smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hs,he]

#print axioms chosenGridPowerScaled
end Q484.HeightGrid
