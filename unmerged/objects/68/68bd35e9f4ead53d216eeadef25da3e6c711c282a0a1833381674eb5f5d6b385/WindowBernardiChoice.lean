import Q484.SingleCrystal.WindowBernardiComplex
namespace Q484.JointCrystal
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2200000
local instance windowChoicePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)

structure WindowBernardiChoice (K : Type) [Field K] [CharZero K]
    (logUnit : Kˣ →* Multiplicative K) where
  q : BernardiRationalPoints W →+ K
  height : BernardiRationalPoints W → K
  sigma : BernardiRationalPoints W → K
  correction : BernardiRationalPoints W → K
  bound : ℕ
  disc : AddSubgroup (BernardiRationalPoints W)
  pos : 0 < bound
  mem : ∀ m : ℕ, bound ∣ m → ∀ A, m • A ∈ disc
  normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun A => sigma A * correction A)) height
  quad : ∀ a y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun A => sigma A * correction A)
    b ↑(a+y) + b ↑(a-y) = 2*b ↑a + 2*b ↑y
  regular : ∀ A ∈ disc, A ≠ 0 → (Nat.sqrt (bernardiX A).den : K) ≠ 0 ∧ sigma A ≠ 0 ∧ correction A ≠ 0 ∧
    bernardiUpperLog logUnit (correction A) = (W.b₂ : K) * q A^2 / 24

theorem window_bernardi_choice (p : Nat.Primes)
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
    ∃ data : WindowBernardiChoice W K logUnit, data.q = q ∧
      data.height = (fun A => algebraMap ℚ_[p.val] K (h A)) ∧
      data.sigma = sigma ∧ data.correction = correction := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  obtain ⟨P,d,z,h,agree,hdef,normalized,n,disc,hn,mem,quad,regular⟩ :=
    window_bernardi_standard W p hW addition localLog lattice sigma K logUnit hg
  refine ⟨P,d,z,h,agree,hdef,?_⟩
  intro q s correction
  exact ⟨⟨q,_,s,correction,n,disc,hn,mem,normalized,quad,regular⟩,rfl,rfl,rfl,rfl⟩

#print axioms window_bernardi_choice
end Q484.JointCrystal
