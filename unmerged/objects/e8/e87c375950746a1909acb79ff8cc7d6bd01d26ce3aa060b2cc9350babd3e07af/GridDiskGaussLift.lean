import Q484.HeightFull.LongPointLift
import Q484.HeightFull.GridDiskGauss
open scoped Classical
namespace Q484.Height.MarkedProjection
open Q484.Crystal Q484.CrystalFull PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 3000000
variable {K L I R D : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field D] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  {J : R → Type} {n : ℕ} (C₀ : WeierstrassCurve.Affine D)
local notation "Pt" => Point (C₀.baseChange K)
theorem gridDiskGaussLift (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    {k : Type} [Field k] [DecidableEq k] (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K)
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (pos : 0 < N) (cop : ¬ p ∣ N)
    (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (R₀ : I → D₀.toAffine.Point) (kill : ∀ i, N • R₀ i = 0) (nz : ∀ i, R₀ i ≠ 0)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (d1 : ((C₀.baseChange K).baseChange ℂ).a₁ = 0)
    (d2 : ((C₀.baseChange K).baseChange ℂ).a₂ = 0)
    (d3 : ((C₀.baseChange K).baseChange ℂ).a₃ = 0)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (π : ℂ →+ (M.map (algebraMap K ℂ)).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      Λ.weierstrassP z = affineCoords (M.map (algebraMap K ℂ)).toAffine (π z) false + (M.map (algebraMap K ℂ)).b₂/12 ∧
      Λ.derivWeierstrassP z = 2*affineCoords (M.map (algebraMap K ℂ)).toAffine (π z) true +
        (M.map (algebraMap K ℂ)).a₁*affineCoords (M.map (algebraMap K ℂ)).toAffine (π z) false + (M.map (algebraMap K ℂ)).a₃)
    (surj : Function.Surjective π)
    (lat : ∀ z, u z = 0 ↔ z ∈ Λ.lattice)
    (U v : L) :
    let E := M.map g
    let r₁ := fun i => affineCoords M.toAffine (jetLabelPoint e (R₀ i)) false
    let r₂ := fun i => affineCoords M.toAffine (jetLabelPoint e (R₀ i)) true
    let X' := fun i => g (r₁ i + M.b₂/12)
    let Y' := fun i => g (2*r₂ i + M.a₁*r₁ i + M.a₃)
    let B' := fun i => g (β (R₀ i))
    let X₀ := fun i => initialX (X' i) (Y' i) (B' i) (g g₂)
    let Y₀ := fun i => initialY (X' i) (Y' i) (B' i) (g g₂)
    let B₀ := fun i => initialB (X' i) (Y' i) (B' i) (g g₂)
    let x := fun i => gridAffineX C₀ (Q i (row i))
    let y := fun i => gridAffineY C₀ (Q i (row i))
    let b := fun i => B i (row i)
    let z := fun i => A.z (row i) (point i)
    let t := fun i => A.t (row i) (point i)
    ∀ (a c' : I → L), (∀ i, ‖a i‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ i, ‖c' i‖ ≤ ((p:ℝ)^6)⁻¹) →
    let P₀ := fun i => jetPointMap M g (jetLabelPoint e (R₀ i))
    let Q₀ := fun i => longGroupPoint E W T (a i)
    (∀ i, g (x i) = affineCoords E.toAffine (P₀ i + Q₀ i) false + E.b₂/12) →
    (∀ i, g (y i) = 2*affineCoords E.toAffine (P₀ i + Q₀ i) true +
      E.a₁*affineCoords E.toAffine (P₀ i + Q₀ i) false + E.a₃) →
    (∀ i, g (b i) = B' i + c' i - longL E W T (a i) - longDiskSlope E (P₀ i) (Q₀ i)) →
    ∀ (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (he : v^2 + E.a₁*U*v + E.a₃*v = U^3 + E.a₂*U^2 + E.a₄*U + E.a₆)
    (hv : v ≠ 0) (hsmall : ‖-1/v‖ < 1) (ht : ‖-U/v‖ ≤ ((p:ℝ)^6)⁻¹),
    ∃ q : L, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let xq := U + E.b₂/12
    let yq := 2*v + E.a₁*U + E.a₃
    let s := -2*xq/yq
    (∀ i, let D' := scalarSeries F' *
      hExpSeries (hJetKernel (jetShift (X₀ i) (a i)) (jetShiftB (B₀ i) (a i) (c' i) 0))
      V i = hValue D' q ∧ V i * hValue D'⁻¹ q = 1 ∧
      ∀ n : ℕ, ‖coeff n D'‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n ∧
        ‖coeff n D'⁻¹‖ * (((p:ℝ)^6)⁻¹)^n ≤ ((p:ℝ)⁻¹)^n) ∧
    (∀ i, V i = hValue (sSeries F') q / hValue (sigmaSeries F') q *
      NormedSpace.exp (hValue (hJetKernel (jetShift (X₀ i) (a i))
        (jetShiftB (B₀ i) (a i) (c' i) 0)) q)) ∧
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k a, z k = z i + z j + periods a → t k = t i + t j + η a →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j a, z j = -z i + periods a → t j = -t i + η a →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by

  intro E r₁ r₂ X' Y' B' X₀ Y₀ B₀ x y b z t a c' ha hc
  refine gridDiskGauss C₀ p g g₂ g₃ Λ H A ex ey d zero dz hf₂ hf₃ u aff zeroes h period
    row point m N Q P B c grid D₀ M e β law pos cop card R₀ kill nz W T d1 d2 d3
    h1 h2 h3 h4 h6 hw hflow U v a c' ha hc ?_
  intro i
  have np : jetLabelPoint e (R₀ i) ≠ 0 := by
    rw [jetLabelPoint_val e _ (kill i)]
    intro he
    have eq : e.symm ⟨R₀ i,kill i⟩ = 0 := Subtype.ext he
    exact nz i (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  obtain ⟨w,_,hs,hx,hy,_⟩ := longPointLift (ζ := H.ζ) (S := H.S) M (algebraMap K ℂ)
    Λ π ker coord surj (fun z hz => (lat z).mp ((zeroes z).mp hz))
    (jetLabelPoint e (R₀ i)) np (β (R₀ i))
  exact ⟨w,hs,hx,hy⟩
#print axioms gridDiskGaussLift
end Q484.Height.MarkedProjection
