import Q484.HeightFull.GridShiftExp
import Q484.HeightDisk.ModelGauss
namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 3000000
variable {K L I R D : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field D] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  {J : R → Type} {n : ℕ} (C₀ : WeierstrassCurve.Affine D)
local notation "Pt" => Point (C₀.baseChange K)
theorem gridShiftGauss (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    ∀ (X₀ Y₀ B₀ : I → ℕ → L) (a c' : I → L),
    (∀ i, HJet (X₀ i) (Y₀ i) (B₀ i) (g g₂)) →
    (∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^2) → (∀ i, ‖Y₀ i 0‖ ≤ (p:ℝ)^2) →
    (∀ i, ‖B₀ i 0‖ ≤ (p:ℝ)^2) → (∀ i, ‖a i‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ i, ‖c' i‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ i, g (x i) = jetShift (X₀ i) (a i) 0) →
    (∀ i, g (y i) = jetShift (Y₀ i) (a i) 0) →
    (∀ i, g (b i) = jetShiftB (B₀ i) (a i) (c' i) 0) →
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
  intro x y b z t X₀ Y₀ B₀ a c' jet hx hy hb ha hc ex' ey' eb hg₂ hg₃ he hv hsmall ht
  obtain ⟨q,hq,hn,law⟩ := gridShiftExp C₀ p g g₂ g₃ Λ H A ex ey d zero dz hf₂ hf₃ u aff zeroes
    h period row point m N Q P B c grid E W T h1 h2 h3 h4 h6 hw hflow U v
    X₀ Y₀ B₀ a c' jet hx hy hb ha hc ex' ey' eb hg₂ hg₃ he hv hsmall ht
  refine ⟨q,hq,hn,?_,law⟩
  intro i D'
  have half : g g₂ / 2 = 6 * (E.b₂ / 12)^2 - E.b₄ := by rw [hg₂,WeierstrassCurve.c₄]; ring
  have gauss := modelGauss p E W T h1 h2 h3 h4 h6 hw hflow (jet i)
    (hx i) (hy i) (hb i) half (ha i) (hc i)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h23 : (p:ℝ)^2 ≤ (p:ℝ)^3 := pow_le_pow_right₀ hp1 (by decide)
  have hb' := (modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow).2.2.2.2.2
  have hg := norm_g₂_long p E.b₂ E.b₄ (g g₂) hb'.1 hb'.2 half
  have sh := (translateJet p (jet i) ((hx i).trans h23)
    (((hy i).trans h23).trans (le_self_pow₀ hp3 (by decide : (2:ℕ) ≠ 0)))
    ((hb i).trans h23) (hg.trans (le_self_pow₀ hp3 (by decide : (3:ℕ) ≠ 0))) (ha i) (hc i)).1
  obtain ⟨init,xi,yi,bi⟩ := initial_spec (g (x i)) (g (y i)) (g (b i)) (g g₂)
  have eq := funext fun n => (init.uniq sh (xi.trans (ex' i)) (yi.trans (ey' i)) (bi.trans (eb i)) n).1
  dsimp only
  rw [initialH,eq,eb i]
  exact ⟨rfl,gauss.2.2.2 q hq,gauss.2.2.1⟩
#print axioms gridShiftGauss
end Q484.Height.MarkedProjection
