import Q484.HeightFull.RankArchTorusDiskSlope
import Q484.HeightFull.ChosenTwistSmall
namespace Q484.Height
open Q484.HeightDisk Q484.Crystal Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData PowerSeries
open Q484.HeightGrid
open scoped Classical
variable {A F K : Type} [AddCommGroup A] [Field F] [NontriviallyNormedField K]
  [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}
set_option maxHeartbeats 2200000
theorem rankArchTorusDiskMu (d : MarkedArchSigmaData τ g₂ x y S lg)
    (D : SigmaExtension A F)
    (realize : ∀ u v w, τ ((D.μ u v w).toMul : F) = sigmaMultiply S (lg u) (lg v) (lg w))
    (σ : F →+* K) (R a c : A) (hr : R ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hra : R+a ≠ 0) (hac : a+c ≠ 0) (hrc : R+c ≠ 0) (ht : R+a+c ≠ 0)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (z q : parameterDisk p K) (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (hz : P a = (e z).val) (hq : P c = (e q).val)
    (hg : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (BR Bs : K)
    (shift : Bs = BR + 0 - longL E W T (z+q).val -
      longDiskSlope E (P R) (longGroupPoint E W T (z+q).val)) :
    σ ((D.μ a R c).toMul : F) =
      (- (-(longL E W T z.val + longL E W T q.val + Bs - BR)))⁻¹ := by
  rw [D.symm a R c]
  exact hpTorGaussMu d D realize σ R a c hr ha hc hra hac hrc ht _
    (rankArchTorusDiskSlope d σ R a c hr ha hc hra hac ht p E W T
      h1 h2 h3 h4 h6 hw hflow H e he z q P inj hz hq hg hx hy BR Bs shift)

theorem rankArchLongLValue (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
    (q : parameterDisk p K) (hn : q.val ≠ 0) :
    hValue (zetaSeries (longX W⁻¹ T E.b₂)) q.val / q.val = longL E W T q.val := by
  let M := longX W⁻¹ T E.b₂
  have h : hValue (scaledZeta M q.val) 1 = q.val⁻¹ * hValue (zetaSeries M) q.val := by
    rw [← hValue_rescale q.val (zetaSeries M),scaledZeta,hValue,hValue,← tsum_mul_left]
    exact tsum_congr fun n => by rw [coeff_C_mul,mul_assoc]
  rw [← (zetaValue p E W T h1 h2 h3 h4 h6 hw hflow q.val q.property hn).2,
    h,div_eq_mul_inv,mul_comm]
#print axioms rankArchTorusDiskMu
#print axioms rankArchLongLValue
theorem rankArchTorusLongMu (d : MarkedArchSigmaData τ g₂ x y S lg)
    (D : SigmaExtension A F)
    (realize : ∀ u v w, τ ((D.μ u v w).toMul : F) = sigmaMultiply S (lg u) (lg v) (lg w))
    (σ : F →+* K) (R a c : A) (hr : R ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hra : R+a ≠ 0) (hac : a+c ≠ 0) (hrc : R+c ≠ 0) (ht : R+a+c ≠ 0)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (z q : parameterDisk p K) (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (hz : P a = (e z).val) (hq : P c = (e q).val)
    (hg : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (nz : z.val ≠ 0) (nq : q.val ≠ 0) (BR Bs : K)
    (shift : Bs = BR + 0 - longL E W T (z+q).val -
      longDiskSlope E (P R) (longGroupPoint E W T (z+q).val)) :
    σ ((D.μ a R c).toMul : F) =
      (- (-(hValue (zetaSeries (longX W⁻¹ T E.b₂)) z.val / z.val +
        hValue (zetaSeries (longX W⁻¹ T E.b₂)) q.val / q.val + Bs - BR)))⁻¹ := by
  rw [rankArchLongLValue p E W T h1 h2 h3 h4 h6 hw hflow z nz,
    rankArchLongLValue p E W T h1 h2 h3 h4 h6 hw hflow q nq]
  exact rankArchTorusDiskMu d D realize σ R a c hr ha hc hra hac hrc ht p E W T
    h1 h2 h3 h4 h6 hw hflow H e he z q P inj hz hq hg hx hy BR Bs shift
#print axioms rankArchTorusLongMu
end Q484.Height

