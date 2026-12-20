import Q484.HeightFull.GridVectorModel
import Q484.HeightFull.VectorDiskLabelCard
import Q484.HeightFull.GridTargetPoint
open scoped Classical
namespace Q484.Height.MarkedProjection
open Q484.Crystal Q484.CrystalFull PowerSeries Q484.HeightGrid Q484.HeightDisk WeierstrassCurve.Affine SigmaPeriods
set_option maxHeartbeats 3000000
variable {K L I R D : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [Field D] [Algebra D K] [DecidableEq K] [Algebra K ℂ]
  {J : R → Type} {n : ℕ} (C₀ : WeierstrassCurve.Affine D)
local notation "Pt" => Point (C₀.baseChange K)
theorem gridModelGauss (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (M : WeierstrassCurve K) (Λ : PeriodPair)
    (H : EllipticChart J) (A : FrameForms J n)
    (ex : H.X = Λ.weierstrassP) (ey : H.Y = Λ.derivWeierstrassP)
    {r : ℂ → ℂ} (d : SlopeDisc H.S r H.X H.Y H.ζ ⊤)
    (zero : ∀ w ∈ Λ.lattice, H.S w = 0)
    (dz : ∀ w, H.S w ≠ 0 → HasDerivAt H.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ (M.c₄/12) = Λ.g₂) (hf₃ : algebraMap K ℂ (M.c₆/216) = Λ.g₃)
    (u : ℂ →+ Point ((C₀.baseChange K).baseChange ℂ))
    (aff : ∀ t, H.S t ≠ 0 → ∃ he, u t = Point.some (H.X t) (H.Y t/2) he)
    (zeroes : ∀ z, H.S z = 0 ↔ u z = 0)
    {periods η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods H.S periods η)
    (period : ∀ a, u (periods a) = 0)
    (row : I → R) (point : I → Fin n → ℂ)
    (m : I → ℕ) (N : ℕ) (Q : I → R → Pt) (P : ∀ i, J i → Pt)
    (B : I → R → K) (c : I → ∀ i, J i → K)
    (grid : ∀ i, GridValues (algebraMap K ℂ) (gridPhysical C₀ (m i) N (Q i) P (B i) (c i)) A H (point i))
    {k : Type} [Field k] [DecidableEq k] (D₀ : WeierstrassCurve k)
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)

    (pos : 0 < N) (cop : ¬ p ∣ N)
    (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (ι : L →+* ℂ) (ext : ι.comp g = algebraMap K ℂ)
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
    (H₀ : AddSubgroup (M.map g).toAffine.Point)
    (φ : parameterDisk p L ≃+ H₀)
    (agree : ∀ q : parameterDisk p L, (φ q).val = longGroupPoint (M.map g) W T q.val)
    {G V₀ : Type} [AddCommGroup G] [AddCommGroup V₀] [Module ℚ V₀]
    (ρ : G →+ (M.map g).toAffine.Point) (onto : Function.Surjective ρ) (key : ρ.ker ≃+ V₀)
    (mark : G → L)
    (chord : ∀ P Q, mark (P+Q) = mark P + mark Q - longDiskSlope (M.map g) (ρ P) (ρ Q))
    (Y Z : I → G) (div : ∀ i, N • Y i = m i • Z i)
    (δ : I → parameterDisk p L) (hr : ∀ i, ρ (Z i) = (φ (δ i)).val)
    (outside : ∀ i, ρ (Y i) ∉ H₀)
    (small : ∀ i, ‖mark (Z i) + longL (M.map g) W T (δ i).val‖ ≤ ((p:ℝ)^6)⁻¹)
    [M.IsElliptic] [(C₀.baseChange K).IsElliptic]
    (s1 : (C₀.baseChange K).a₁ = 0) (s2 : (C₀.baseChange K).a₂ = 0)
    (s3 : (C₀.baseChange K).a₃ = 0) (s4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (s6 : (C₀.baseChange K).a₆ = -M.c₆/864)
    (matchY : ∀ i, ρ (Y i) = jetPointMap M g
      ((gridModelEquiv M.toAffine (C₀.baseChange K) s1 s2 s3 s4 s6).symm (Q i (row i))))
    (matchB : ∀ i, g (B i (row i)) = mark (Y i))
    (target : (M.map g).toAffine.Point)
    (large : (p:ℝ)^12 ≤ ‖affineCoords (M.map g).toAffine target false‖) :
    let U := affineCoords (M.map g).toAffine target false
    let v := affineCoords (M.map g).toAffine target true
    let E := M.map g
    let a := fun i => (longDivisionParam p N cop (δ i) (m i)).val
    let c' := fun i => (m i:L)*(mark (Z i) + longL E W T (δ i).val)/(N:L)
    ∃ (β : D₀.toAffine.Point → K) (R₀ : I → D₀.toAffine.Point),
    JetModelSlopeLaw D₀ M e β ∧ (∀ i, N • R₀ i = 0 ∧ R₀ i ≠ 0) ∧
    (∀ i, ρ (Y i) = jetPointMap M g (jetLabelPoint e (R₀ i)) + longGroupPoint E W T (a i)) ∧
    let r₁ := fun i => affineCoords M.toAffine (jetLabelPoint e (R₀ i)) false
    let r₂ := fun i => affineCoords M.toAffine (jetLabelPoint e (R₀ i)) true
    let X' := fun i => g (r₁ i + M.b₂/12)
    let Y' := fun i => g (2*r₂ i + M.a₁*r₁ i + M.a₃)
    let B' := fun i => g (β (R₀ i))
    let X₀ := fun i => initialX (X' i) (Y' i) (B' i) (g (M.c₄/12))
    let Y₀ := fun i => initialY (X' i) (Y' i) (B' i) (g (M.c₄/12))
    let B₀ := fun i => initialB (X' i) (Y' i) (B' i) (g (M.c₄/12))
    let x := fun i => gridAffineX C₀ (Q i (row i))
    let y := fun i => gridAffineY C₀ (Q i (row i))
    let b := fun i => B i (row i)
    let z := fun i => A.z (row i) (point i)
    let t := fun i => A.t (row i) (point i)
    ∃ q : L, ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g (M.c₄/12))) q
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
  have cardL := jetPointMap_card_extend D₀ M e g card pos (algebraMap K ℂ) ι ext Λ π ker coord surj
  let U := affineCoords (M.map g).toAffine target false
  let v := affineCoords (M.map g).toAffine target true
  obtain ⟨he,hv,hs,ht⟩ := gridTargetPoint (M.map g) p h1 h2 h3 h4 h6 target large
  have hg₂ : g (M.c₄/12) = (M.map g).c₄/12 := by rw [map_div₀, WeierstrassCurve.map_c₄]; simp only [map_ofNat]
  have hg₃ : g (M.c₆/216) = (M.map g).c₆/216 := by rw [map_div₀, WeierstrassCurve.map_c₆]; simp only [map_ofNat]
  obtain ⟨β,R₀,law,kill,proj,hg⟩ := gridVectorModel C₀ p g (M.c₄/12) (M.c₆/216) Λ H A ex ey d zero dz
    hf₂ hf₃ u aff zeroes h period row point m N Q P B c grid D₀ M e pos cop card cardL W T
    d1 d2 d3 h1 h2 h3 h4 h6 hw hflow π ker coord surj lat H₀ φ agree ρ onto key mark chord
    Y Z div δ hr outside small s1 s2 s3 s4 s6 matchY U v
  exact ⟨β,R₀,law,kill,proj,hg matchB hg₂ hg₃ he hv hs ht⟩
#print axioms gridModelGauss
end Q484.Height.MarkedProjection

