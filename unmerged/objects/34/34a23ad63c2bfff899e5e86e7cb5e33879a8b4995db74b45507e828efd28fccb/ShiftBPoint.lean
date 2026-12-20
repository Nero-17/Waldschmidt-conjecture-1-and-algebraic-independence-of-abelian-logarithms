import Q484.HeightFull.ShortPointShift
import Q484.HeightFull.ShiftBInitial
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk PowerSeries WeierstrassCurve.Affine SigmaPeriods
variable {D K L : Type} [Field D] [NormedField K] [CharZero K] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
  (C₀ : WeierstrassCurve.Affine D)
theorem shift_b_point (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))

    (u : ℂ →+ Point ((C₀.baseChange K).baseChange ℂ))
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 ↔ u w = 0) (onto : Function.Surjective u)
    (Q : Point (C₀.baseChange K)) (hQ : Q ≠ 0) (b : K) (q : L)
    (hx : ‖g (gridAffineX C₀ Q)‖ ≤ (p:ℝ)^2) (hy : ‖g (gridAffineY C₀ Q)‖ ≤ (p:ℝ)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0) (v : L) :
    let x := gridAffineX C₀ Q
    let y := gridAffineY C₀ Q
    let F := longX W⁻¹ T E.b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3

    jetShiftB (initialB (g x) (g y) (g b) (g g₂)) q v 0 =
      g b + v - q⁻¹ - hValue (derivative (sigmaLog F)) q - (g y-yq)/(2*(g x-xq)) := by
  obtain ⟨z,t,hs,fx,fy,fb⟩ := pointShiftInitial (ζ := ζ) C₀ Λ u aff zeroes onto Q hQ b
  exact shift_b_initial p (algebraMap K ℂ) g g₂ g₃ Λ d simple zero dz hf₂ hf₃ E W T
    h1 h2 h3 h4 h6 hw hflow (gridAffineX C₀ Q) (gridAffineY C₀ Q) b q hx hy hb hg₂ hg₃
    hq hn z t hs fx fy fb v
#print axioms shift_b_point
end Q484.Height
