import Q484.Height.BernardiActualLie
import Q484.Height.BernardiUpperExist
import Q484.SingleCrystal.WindowBernardiDisc

namespace Q484.JointCrystal
open PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2200000
local instance windowLiePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)
theorem window_bernardi_lie (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (ha : ∀ᶠ a : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      bernardiActualLog W p.val d (a.1+a.2) =
        bernardiActualLog W p.val d a.1 + bernardiActualLog W p.val d a.2)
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
  obtain ⟨z,agree,hz,L,hl,h,hh,_⟩ := bernardi_actual_lie W p hW origin d ha complexChart g cg dg f df hf hd curv fw
  obtain ⟨H,hH,_⟩ := bernardi_upper_exist p.val K logUnit hg L hl W (bernardiActualPoint W p.val) z hz d hh
  have eq := (bernardi_upper_pair p.val K logUnit hg L hl W (bernardiActualPoint W p.val) z hz d hh hH).1
  rw [eq] at hH
  refine ⟨z,h,agree,?_,?_⟩
  · obtain ⟨l,hl,rfl⟩ := hl
    exact ⟨l,hl,hh⟩
  let q := (algebraMap ℚ_[p.val] K).toAddMonoidHom.comp z
  have hq : Tendsto q (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) := by
    have h0 : Tendsto (algebraMap ℚ_[p.val] K) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_algebraMap ℚ_[p.val] K).tendsto 0
    exact h0.comp hz
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [agree,(bernardi_actual_log W p.val d (origin p)).2] with A e hc hn
    obtain ⟨b,_,_,hb⟩ := hc hn
    change algebraMap ℚ_[p.val] K (z A) ≠ 0
    apply (map_ne_zero _).mpr
    rw [e]
    intro he
    rw [he, BernardiAnalytic.zero_w, zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  exact window_disc_sigma p.val (bernardiActualPoint W p.val) bernardiX q _ logUnit hg
    (bernardiChartMap (algebraMap ℚ K) d)
    (by change algebraMap ℚ K 0 = 0; exact map_zero _)
    (by change algebraMap ℚ K 0 = 0; exact map_zero _) hH hq nz W.b₂

#print axioms window_bernardi_lie
end Q484.JointCrystal
