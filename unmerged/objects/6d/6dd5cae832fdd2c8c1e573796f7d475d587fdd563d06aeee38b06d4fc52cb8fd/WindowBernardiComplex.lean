import Q484.SingleCrystal.WindowBernardiOrigin
import Q484.HeightFull.RankStandardSigma
import Q484.HeightFull.RankStandardLattice
import Q484.HeightFull.RankAnalyticPeriodPole
import Q484.HeightFull.RankAnalyticPeriodEquation
import Q484.HeightFull.RankAnalyticPole
import Q484.HeightFull.RankAnalyticWeierstrass
import Q484.HeightFull.RankAnalyticNormalized
import Q484.HeightFull.RankAnalyticChart
namespace Q484.JointCrystal
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2200000
local instance windowComplexPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)
theorem window_bernardi_complex (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (K : Type) [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p.val] K]
    (logUnit : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) logUnit) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ (z : BernardiRationalPoints W →+ ℚ_[p.val]) (h : BernardiRationalPoints W → ℚ_[p.val]),
    (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
    (∃ l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val], NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h) ∧
    let q := (algebraMap ℚ_[p.val] K).toAddMonoidHom.comp z
    let sigma := fun A => bernardiSum (PowerSeries.map (algebraMap ℚ K) P + C ((W.b₂ : K)/12)) (q A)
    let correction := fun A => NormedSpace.exp (((W.b₂ : K)/12)*q A^2/2)
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun A => sigma A * correction A)
    BernardiNormalized b (fun A => algebraMap ℚ_[p.val] K (h A)) ∧
    ∃ (n : ℕ) (disc : AddSubgroup (BernardiRationalPoints W)), 0 < n ∧
      (∀ m : ℕ, n ∣ m → ∀ A, m • A ∈ disc) ∧
      (∀ a y : disc, b ↑(a+y) + b ↑(a-y) = 2*b ↑a + 2*b ↑y) ∧
      (∀ A ∈ disc, A ≠ 0 → (Nat.sqrt (bernardiX A).den : K) ≠ 0 ∧ sigma A ≠ 0 ∧ correction A ≠ 0 ∧
        bernardiUpperLog logUnit (correction A) = (W.b₂ : K) * q A^2 / 24) := by
  obtain ⟨L,h2,h3⟩ := rankStandardLattice W hW lattice
  obtain ⟨σ,periods,quasi,h,odd,zeros,lat⟩ := rankStandardSigma L sigma
  obtain ⟨he,hd⟩ := rankAnalyticPeriodEquation W L h2 h3
  obtain ⟨U,hu,hu0,hx⟩ := rankAnalyticPeriodPole L
  obtain ⟨V,hv,hv0,hy⟩ := rankAnalyticPole L.weierstrassP L.derivWeierstrassP U hu hu0 hx hd
  obtain ⟨chart,hc⟩ := rankComplexChart W L.weierstrassP L.derivWeierstrassP U V hu hv hv0 hx hy hd
    (rankAnalyticWeierstrass W L.weierstrassP L.derivWeierstrassP he)
  obtain ⟨S,g,cg,dg,hf,hdf,curv,fw⟩ := rankAnalyticNormalized W chart h L odd zeros lat hc
  exact window_bernardi_origin W p hW addition localLog d chart g cg dg S (deriv S) hf hdf curv fw K logUnit hg

#print axioms window_bernardi_complex

theorem window_bernardi_standard (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (K : Type) [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p.val] K]
    (logUnit : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) logUnit) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ (P : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) P)
      (z : BernardiRationalPoints W →+ ℚ_[p.val]) (h : BernardiRationalPoints W → ℚ_[p.val]),
    (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      z A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
    (∃ l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val], NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) P) (z B))) h) ∧
    let q := (algebraMap ℚ_[p.val] K).toAddMonoidHom.comp z
    let sigma := fun A => bernardiSum (PowerSeries.map (algebraMap ℚ K) P + C ((W.b₂ : K)/12)) (q A)
    let correction := fun A => NormedSpace.exp (((W.b₂ : K)/12)*q A^2/2)
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun A => sigma A * correction A)
    BernardiNormalized b (fun A => algebraMap ℚ_[p.val] K (h A)) ∧
    ∃ (n : ℕ) (disc : AddSubgroup (BernardiRationalPoints W)), 0 < n ∧
      (∀ m : ℕ, n ∣ m → ∀ A, m • A ∈ disc) ∧
      (∀ a y : disc, b ↑(a+y) + b ↑(a-y) = 2*b ↑a + 2*b ↑y) ∧
      (∀ A ∈ disc, A ≠ 0 → (Nat.sqrt (bernardiX A).den : K) ≠ 0 ∧ sigma A ≠ 0 ∧ correction A ≠ 0 ∧
        bernardiUpperLog logUnit (correction A) = (W.b₂ : K) * q A^2 / 24) := by
  obtain ⟨P,⟨d⟩⟩ := bernardi_chart_exists W
  exact ⟨P, d, window_bernardi_complex W p hW addition localLog d lattice sigma K logUnit hg⟩

#print axioms window_bernardi_standard
end Q484.JointCrystal
