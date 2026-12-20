import Q484.HeightFull.NormalizedXPeriod
import Q484.HeightFull.HJetComplexInitial
import Q484.HeightFull.HValueModelLaw
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem receive_H_period (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (x y b : I → K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
        (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (fx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (fy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (fb : ∀ i, f (b i) = t i - ζ (z i)) :
    ∃ F : PowerSeries K, PowerSeries.map f F = shortLaurent S ∧
    PowerSeries.map g F = longX W⁻¹ T E.b₂ ∧
    (∀ i, ShortSeries (PowerSeries.map f (initialH F (x i) (y i) (b i) g₂))
      (fun u => shortFrame S (-2 * Λ.weierstrassP u / Λ.derivWeierstrassP u) u (z i) (t i))) ∧
    let F' := longX W⁻¹ T E.b₂
    ReceiveLaw f g (fun i => initialH F (x i) (y i) (b i) g₂)
      (sSeries F) F (C (-2) * ySeries F)
      (fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q)
      (q * hValue (sSeries F') q) (hValue F' q / q^2) ((-2) * hValue (ySeries F') q / q^3) p := by
  obtain ⟨F,hf,hg⟩ := normalizedX_period f g g₂ g₃ Λ d zero dz hf₂ hf₃ E W T hw hflow hg₂ hg₃
  refine ⟨F,hf,hg,fun i => ?_,?_⟩
  · refine shortSeries_initialH Λ d simple zero dz (t i) (hs i) f F ?_ _ _ _ _ hf₂ (fx i) (fy i) (fb i)
    rw [hf]
    exact shortLaurent_series d ((short_sigma_near d).mono dz)
  · refine receive_H_model_g₂ p f g F E W T h1 h2 h3 h4 h6 hw hflow x y b g₂ q hx hy hb ?_ hq hn hg
    rw [hg₂,WeierstrassCurve.c₄]
    ring
#print axioms receive_H_period
end Q484.Height
