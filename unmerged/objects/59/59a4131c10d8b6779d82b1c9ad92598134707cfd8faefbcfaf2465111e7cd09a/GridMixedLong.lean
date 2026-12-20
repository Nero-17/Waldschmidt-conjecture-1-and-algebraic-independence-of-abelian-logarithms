import Q484.HeightFull.HValueLongShift
namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 900000
variable {K L I R D : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field D] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  {J : R → Type} {n : ℕ} (C₀ : WeierstrassCurve.Affine D)
local notation "Pt" => Point (C₀.baseChange K)
theorem gridMixedLong (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    (H : EllipticChart J) (A : FrameForms J n)
    (ex : H.X = Λ.weierstrassP) (ey : H.Y = Λ.derivWeierstrassP)
    {r : ℂ → ℂ} (d : SlopeDisc H.S r H.X H.Y H.ζ ⊤)
    (zero : ∀ w ∈ Λ.lattice, H.S w = 0)
    (dz : ∀ w, H.S w ≠ 0 → HasDerivAt H.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (u : ℂ →+ Point ((C₀.baseChange K).baseChange ℂ))
    (aff : ∀ t, H.S t ≠ 0 → ∃ he, u t = Point.some (H.X t) (H.Y t/2) he)
    (zeroes : ∀ z, H.S z = 0 ↔ u z = 0)
    {periods η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods H.S periods η)
    (period : ∀ a, u (periods a) = 0)
    (row : I → R) (point : I → Fin n → ℂ)
    (m : I → ℕ) (N : ℕ) (Q : I → R → Pt) (P : ∀ i, J i → Pt)
    (B : I → R → K) (c : I → ∀ i, J i → K)
    (grid : ∀ i, GridValues (algebraMap K ℂ) (gridPhysical C₀ (m i) N (Q i) P (B i) (c i)) A H (point i))
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))

    (U v : L) :
    let x := fun i => gridAffineX C₀ (Q i (row i))
    let y := fun i => gridAffineY C₀ (Q i (row i))
    let b := fun i => B i (row i)
    let z := fun i => A.z (row i) (point i)
    let t := fun i => A.t (row i) (point i)
    ∀ (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
      (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (he : v^2 + E.a₁*U*v + E.a₃*v = U^3 + E.a₂*U^2 + E.a₄*U + E.a₆)
    (hv : v ≠ 0) (hsmall : ‖-1/v‖ < 1) (ht : ‖-U/v‖ ≤ ((p:ℝ)^6)⁻¹),
    ∃ q : L, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let xq := U + E.b₂/12
    let yq := 2*v + E.a₁*U + E.a₃
    let s := -2*xq/yq
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k a, z k = z i + z j + periods a → t k = t i + t j + η a →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j a, z j = -z i + periods a → t j = -t i + η a →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  intro x y b z t hx hy hb hg₂ hg₃ he hv hsmall ht
  have dd := d
  rw [ex,ey] at dd
  apply receive_H_long_shift p (algebraMap K ℂ) g g₂ g₃ Λ dd h.simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow x y b U v hx hy hb hg₂ hg₃ he hv hsmall ht z t periods η
  intro i a
  have hi := gridPeriodInitial C₀ H A (point i) d u aff zeroes h period (m i) N (Q i)
    P (B i) (c i) (grid i) (row i) a
  rw [ex,ey] at hi
  exact hi
#print axioms gridMixedLong
end Q484.Height.MarkedProjection

