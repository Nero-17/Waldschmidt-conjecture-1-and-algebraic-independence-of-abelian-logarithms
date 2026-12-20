import Q484.HeightFull.HValueModelLaw
import Q484.HeightFull.ValuationSlope
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 1500000
theorem receive_H_integral (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (F : PowerSeries K)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (O : ValuationSubring L) (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    (h1 : E.a₁ ∈ O) (h2 : E.a₂ ∈ O) (h3 : E.a₃ ∈ O)
    (h4 : E.a₄ ∈ O) (h6 : E.a₆ ∈ O)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (g₂ : K) (q : L)
    (u v : I → L) (hu : ∀ i, u i ∈ O)
    (curve : ∀ i, v i ^ 2 + E.a₁*u i*v i + E.a₃*v i =
      u i ^ 3 + E.a₂*u i ^ 2 + E.a₄*u i + E.a₆)
    (mx : ∀ i, g (x i) = u i + E.b₂/12)
    (my : ∀ i, g (y i) = 2*v i + E.a₁*u i + E.a₃)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg : g g₂ = E.b₂^2 / 12 - 2 * E.b₄)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    (hF : PowerSeries.map g F = longX W⁻¹ T E.b₂) :
    let F' := longX W⁻¹ T E.b₂
    ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F)
      (fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q)
      (q * hValue (sSeries F') q) (hValue F' q / q^2) ((-2) * hValue (ySeries F') q / q^3) p := by
  have one : 1 ≤ (p : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  refine receive_H_model_g₂ p f g F E W T (bound _ h1) (bound _ h2) (bound _ h3)
    (bound _ h4) (bound _ h6) hw hflow x y b g₂ q ?_ ?_ hb hg hq hn hF
  · intro i
    rw [mx]
    have h := (long_b_integral E (bound _ h1) (bound _ h2) (bound _ h3) (bound _ h4)).1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((bound _ (hu i)).trans one) (norm_b₂_div_twelve p _ h))
  · intro i
    rw [my]
    have hv := Q484.Height.valuation_ordinate O h1 h2 h3 h4 h6 (curve i) (hu i)
    have two : (2 : L) ∈ O.toSubring := by
      simpa using O.toSubring.natCast_mem 2
    exact (bound _ (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem two hv)
      (O.toSubring.mul_mem h1 (hu i))) h3)).trans one

#print axioms receive_H_integral
end Q484.HeightDisk
