import Q484.HeightFull.HValuePeriodShift
namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
variable {K L I R : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field R] [Algebra R K] [DecidableEq K] [Algebra K ℂ]
  {J : I → Type} {n : ℕ}
set_option maxHeartbeats 3000000
theorem chosen_grid_law (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    (D : WeierstrassCurve.Affine R) (C : EllipticChart J) (A : FrameForms J n) (v : Fin n → ℂ)
    {f : ℂ → ℂ} (d : SlopeDisc C.S f C.X C.Y C.ζ ⊤)
    (zero : ∀ w ∈ Λ.lattice, C.S w = 0)
    (ex : C.X = Λ.weierstrassP) (ey : C.Y = Λ.derivWeierstrassP)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (u : ℂ →+ Point ((D.baseChange K).baseChange ℂ))
    (aff : ∀ t, C.S t ≠ 0 → ∃ he, u t = Point.some (C.X t) (C.Y t/2) he)
    (zeroes : ∀ z, C.S z = 0 ↔ u z = 0)
    (periods η : ℤ × ℤ →+ ℂ) (h : SigmaPeriods C.S periods η)
    (period : ∀ a, u (periods a) = 0)
    (m N : ℕ) (Q : I → Point (D.baseChange K)) (P : ∀ i, J i → Point (D.baseChange K))
    (b : I → K) (c : ∀ i, J i → K)
    (grid : GridValues (algebraMap K ℂ) (gridPhysical D m N Q P b c) A C v)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (q : L)
    (hx : ∀ i, ‖g (gridAffineX D (Q i))‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (gridAffineY D (Q i))‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
    :
    let x := fun i => gridAffineX D (Q i)
    let y := fun i => gridAffineY D (Q i)
    let z := fun i => A.z i v
    let t := fun i => A.t i v
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let s := q * hValue (sSeries F') q
    let xq := hValue F' q / q^2
    let yq := (-2) * hValue (ySeries F') q / q^3
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k a, z k = z i + z j + periods a → t k = t i + t j + η a →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j a, z j = -z i + periods a → t j = -t i + η a →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  intro x y z t
  have shift := gridPeriodInitial D C A v d u aff zeroes h period m N Q P b c grid
  have dz := C.hζ
  rw [ex,ey] at d shift
  rw [ex] at dz
  exact receive_H_period_shift p (algebraMap K ℂ) g g₂ g₃ Λ d h.simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow x y b q hx hy hb hg₂ hg₃ hq hn z t periods η shift

#print axioms chosen_grid_law
end Q484.Height.MarkedProjection
