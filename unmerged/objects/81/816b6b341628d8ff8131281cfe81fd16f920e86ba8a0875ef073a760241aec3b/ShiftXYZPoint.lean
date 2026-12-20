import Q484.HeightFull.ShiftBPoint
import Q484.HeightFull.ReceivePointShift
namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk PowerSeries WeierstrassCurve.Affine SigmaPeriods
variable {D K L : Type} [Field D] [NormedField K] [CharZero K] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
  (C₀ : WeierstrassCurve.Affine D)
theorem shift_xyz_point (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    (d1 : C₀.a₁ = 0) (d2 : C₀.a₂ = 0) (d3 : C₀.a₃ = 0)
    (Q : Point (C₀.baseChange K)) (hQ : Q ≠ 0) (b : K) (q : L)
    (hx : ‖g (gridAffineX C₀ Q)‖ ≤ (p:ℝ)^2) (hy : ‖g (gridAffineY C₀ Q)‖ ≤ (p:ℝ)^2)
    (hb : ‖g b‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0) (v : L) :
    let x := gridAffineX C₀ Q
    let y := gridAffineY C₀ Q
    let F := longX W⁻¹ T E.b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let U := jetShift (initialX (g x) (g y) (g b) (g g₂)) q 0
    let V := jetShift (initialY (g x) (g y) (g b) (g g₂)) q 0
    g x ≠ xq ∧ (g x-xq)^2*(U+g x+xq)=(g y-yq)^2/4 ∧ (g x-xq)*(V+g y)=(g y-yq)*(g x-U) ∧
    jetShiftB (initialB (g x) (g y) (g b) (g g₂)) q v 0 =
      g b + v - q⁻¹ - hValue (derivative (sigmaLog F)) q - (g y-yq)/(2*(g x-xq)) := by
  obtain ⟨hne,hx',hy'⟩ := receive_point_shift_pair C₀ p g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow u aff zeroes onto d1 d2 d3 Q hQ b q hx hy hb hg₂ hg₃ hq hn
  exact ⟨hne,hx',hy',shift_b_point C₀ p g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow u aff zeroes onto Q hQ b q hx hy hb hg₂ hg₃ hq hn v⟩
#print axioms shift_xyz_point
end Q484.Height

