import Q484.HeightFull.MarkIntegral
import Q484.HeightFull.HValueTorsionGroup
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem receive_H_integral_group (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (O : ValuationSubring L) (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    (h1 : E.a₁ ∈ O) (h2 : E.a₂ ∈ O) (h3 : E.a₃ ∈ O)
    (h4 : E.a₄ ∈ O) (h6 : E.a₆ ∈ O)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (q : L)
    (u v : I → L) (hu : ∀ i, u i ∈ O)
    (curve : ∀ i, v i ^ 2 + E.a₁*u i*v i + E.a₃*v i =
      u i ^ 3 + E.a₂*u i ^ 2 + E.a₄*u i + E.a₆)
    (mx : ∀ i, g (x i) = u i + E.b₂/12)
    (my : ∀ i, g (y i) = 2*v i + E.a₁*u i + E.a₃)
    (orbit : ∀ i, ∃ (n : ℕ) (a : ℕ → I), ¬ p ∣ n+2 ∧ a 0 = i ∧ b (a n) = -b i ∧
      ∀ k, k < n → (b (a k) + b i - b (a (k+1)))^2 = x (a k) + x i + x (a (k+1))) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
        (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (fx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (fy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (fb : ∀ i, f (b i) = t i - ζ (z i)) :
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let s := q * hValue (sSeries F') q
    let xq := hValue F' q / q^2
    let yq := (-2) * hValue (ySeries F') q / q^3
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k, z k = z i + z j → t k = t i + t j →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j, z j = -z i → t j = -t i →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  have one : 1 ≤ (p : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  refine receive_H_torsion_group p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ E W T
    (bound _ h1) (bound _ h2) (bound _ h3) (bound _ h4) (bound _ h6)
    hw hflow x y b q ?_ ?_ orbit hg₂ hg₃ hq hn z t hs fx fy fb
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

#print axioms receive_H_integral_group
end Q484.Height

