import Q484.SingleCrystal.WindowBernardiLie
import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankStandardParam
import Q484.HeightFull.RankLocalLaw
import Q484.HeightFull.RankLocalPrimitive
import Q484.HeightFull.RankAnalyticExp
namespace Q484.JointCrystal
open PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2200000
local instance windowOriginPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)
theorem window_bernardi_origin (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g))) e ∧
      complexChart.w z*(e*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q)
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
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  have topology : ∀ q, top q = rankProjectiveTopology W q := fun _ => rfl
  letI grp : ∀ q, IsTopologicalAddGroup (bernardiFibre W q) :=
    fun q => rankStandardTopologyGroup W q rfl (addition W q hW)
  letI compact : ∀ q, CompactSpace (bernardiFibre W q) :=
    fun q => rankStandardTopologyCompact W q hW
  letI sep : ∀ q, TotallySeparatedSpace (bernardiFibre W q) :=
    fun q => rankStandardTopology W q rfl
  have origin (q : Nat.Primes) : BernardiOrigin W q.val := by
    obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hl⟩ := rankAnalyticLift W topology q
    exact bernardi_actual_topology W q.val x y z cx cy cz hx hy hz hl
  obtain ⟨u,w,param⟩ := rankStandardParam W p hW topology
  obtain ⟨log,root,hl,hz,cr,hr,hdr,add⟩ := rankLongPrimitive W p hW localLog (origin p) u w param
  obtain ⟨hu,hut,htu,wy,hw,hw0⟩ := param
  obtain ⟨v,law,localParam,ll⟩ := rankLocalLaw W p (origin p) u w log hu hut htu wy hw hw0 add
  obtain ⟨cu,tu,ut,hF⟩ := localParam
  obtain ⟨e,hmap,hadd,ht⟩ := rankAnalyticExp W p d (origin p) v law cu tu ut hF
    (ll d (rankLocalPrimitive (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d) log hl hz root cr hr hdr))
  exact window_bernardi_lie W p hW origin d
    (bernardi_exp_coordinate W p.val d (origin p) e hmap hadd
      (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)) ht)
    complexChart g cg dg f df hf hd curv fw K logUnit hg

#print axioms window_bernardi_origin
end Q484.JointCrystal
