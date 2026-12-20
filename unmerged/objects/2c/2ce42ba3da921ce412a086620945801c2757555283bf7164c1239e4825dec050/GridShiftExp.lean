import Q484.HeightFull.GridMixedLong
import Q484.HeightFull.SmallJetInitial
import Q484.HeightFull.ShiftInitialExp
namespace Q484.Height.MarkedProjection
open PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 3000000
variable {K L I R D : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field D] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  {J : R → Type} {n : ℕ} (C₀ : WeierstrassCurve.Affine D)
local notation "Pt" => Point (C₀.baseChange K)
theorem gridShiftExp (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
  obtain ⟨hW,hA,hT,hA1,hT1,hb₂,hb₄⟩ := modelCoefficients p E W T h1 h2 h3 h4 h6 hw hflow
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hg : ‖g g₂ / 2‖ ≤ (p:ℝ)^3 := by
    have hsq : ‖E.b₂ ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb₂
    have htwo : ‖(2 : L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 2
    rw [hg₂,show E.c₄/12 = E.b₂^2/12 - 2*E.b₄ by rw [WeierstrassCurve.c₄]; ring,
      div_eq_mul_inv _ (2 : L),norm_mul,pow_succ (p:ℝ) 2]
    refine mul_le_mul ?_ (disk_inv_two p) (norm_nonneg _) (by positivity)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_b₂_div_twelve p _ hsq) ?_)
    rw [norm_neg,norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) htwo).trans hb₄).trans (one_le_pow₀ hp1)
  have bd (i : I) := smallJetInitial p (jet i) (hx i) (hy i) (hb i)
    (hg.trans (pow_le_pow_right₀ hp1 (by decide))) (ha i)
    ((hc i).trans ((inv_le_one_of_one_le₀ (one_le_pow₀ hp1)).trans (one_le_pow₀ hp1)))
  obtain ⟨q,hq,hn,law⟩ := gridMixedLong C₀ p g g₂ g₃ Λ H A ex ey d zero dz hf₂ hf₃ u aff zeroes
    h period row point m N Q P B c grid E W T h1 h2 h3 h4 h6 hw hflow U v
    (fun i => by rw [ex' i]; exact (bd i).1)
    (fun i => by rw [ey' i]; exact (bd i).2.1)
    (fun i => by rw [eb i]; exact (bd i).2.2) hg₂ hg₃ he hv hsmall ht
  refine ⟨q,hq,hn,?_,law⟩
  intro i
  dsimp only
  rw [ex' i,ey' i,eb i]
  exact shiftInitialExp p W⁻¹ T E.a₁ E.b₂ hW hA hT hA1 hT1 hb₂
    (jet i) (hx i) (hy i) (hb i) hg (ha i) (hc i) q hq
#print axioms gridShiftExp
end Q484.Height.MarkedProjection
