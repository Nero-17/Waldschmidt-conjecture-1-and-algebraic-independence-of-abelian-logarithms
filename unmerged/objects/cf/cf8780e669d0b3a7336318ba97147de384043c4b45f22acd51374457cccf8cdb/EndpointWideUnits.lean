import Q484.SignedFull.EndpointWideCoordinates
import Q484.SignedFull.DirectPsiOrbitRecvUnit

namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid
set_option maxHeartbeats 1600000

theorem endpointWideUnits {K F : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [Field F] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (root ρ : F) {N : ℕ} (hn : N ≠ 0) (ht : root^N = 1)
    (D : PowerSeries K) (x y b g q r v a : K) (n : ℕ)
    (hs : UnitBound ((p:ℝ)^3) (scalarSeries D))
    (hg : ‖g / 2‖ ≤ ((p:ℝ)^3)^3)
    (hx : ‖x‖ ≤ (p:ℝ)^3) (hy : ‖y‖ ≤ ((p:ℝ)^3)^2) (hb : ‖b‖ ≤ (p:ℝ)^3)
    (ha : ‖a‖ ≤ (p:ℝ)^6)
    {depth : ℕ} (hd : 39 ≤ depth)
    (hq : ‖q‖ ≤ ((p:ℝ)^depth)⁻¹) (hr : ‖r‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hv : v = hValue (initialH D x y b g) q)
    (tor : σ root * NormedSpace.exp ((n:K) * a * r) * v = σ ρ) :
    ‖v‖ = 1 ∧ ‖NormedSpace.exp ((n:K) * a * r)‖ = 1 ∧
      ∀ sign : Bool, ‖σ (if sign then ρ else ρ⁻¹)‖ = 1 := by
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have h1 : 1 ≤ (p:ℝ) := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec x y b g
  have hx₀ : ‖initialX x y b g 0‖ ≤ (p:ℝ)^3 := by rw [ex]; exact hx
  have hy₀ : ‖initialY x y b g 0‖ ≤ ((p:ℝ)^3)^2 := by rw [ey]; exact hy
  have hb₀ : ‖initialB x y b g 0‖ ≤ (p:ℝ)^3 := by rw [eb]; exact hb
  have hu := kernel_unit p (initialX x y b g) b (scalarSeries D)
    (fun m => (jet.bound (one_le_pow₀ h1) hx₀ hy₀ hb₀ hg m).1) hb hs
  have hq6 := hq.trans ((inv_le_inv₀ (by positivity) (by positivity : 0 < (p:ℝ)^6)).mpr
    (pow_le_pow_right₀ h1 (show 6 ≤ depth by omega)))
  have hv1 : ‖v‖ = 1 := by rw [hv]; exact (hu.disk h2 le_rfl).1.norm_hValue hq6
  have hn1 : ‖(n:K)‖ ≤ 1 := by
    clear tor; induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_one]))
  have hr8 := hr.trans ((inv_le_inv₀ (by positivity) (by positivity : 0 < (p:ℝ)^8)).mpr
    (pow_le_pow_right₀ h1 (show 8 ≤ depth by omega)))
  have he : ‖NormedSpace.exp ((n:K)*a*r)‖ = 1 := by
    apply recv_exp_unit p
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hn1 ha (norm_nonneg _) zero_le_one) hr8
      (norm_nonneg _) (by positivity)).trans ?_
    rw [one_mul, show (8:ℕ) = 6+2 by decide, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hroot : ‖σ root‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
    rw [← norm_pow, ← map_pow, ht, map_one, norm_one, one_pow]
  have hρ : ‖σ ρ‖ = 1 := by rw [← tor,norm_mul,norm_mul,hroot,he,hv1,one_mul,one_mul]
  refine ⟨hv1,he,?_⟩
  intro sign
  cases sign <;> simp [hρ]

#print axioms endpointWideUnits
end Q484.Signed.Direct
