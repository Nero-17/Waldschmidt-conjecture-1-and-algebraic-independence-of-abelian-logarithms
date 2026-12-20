import Q484.HeightComplex.RankChiShort
import Q484.HeightFull.RankAnalyticLift
import Q484.Height.BernardiActualExp
namespace Q484.Height
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
local instance rankChiPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankChiNeighborhood (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ q, TopologicalSpace (bernardiFibre W q)]
    (topology : ∀ q, top q = rankProjectiveTopology W q)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) :
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + C ((W.b₂ : ℚ_[p.val])/12)
    ∃ U ∈ 𝓝 (0 : bernardiFibre W p), ∃ V ∈ 𝓝 (0 : ℚ_[p.val]),
      ∀ A, A ≠ 0 → bernardiActualPoint W p.val A ∈ U → q A ∈ V →
      q A ≠ 0 ∧ bernardiSum short (q A) ≠ 0 ∧
      cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) =
        (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * (q A)^n) / bernardiSum short (q A) := by
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W topology p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [eq,(bernardi_actual_log W p.val d origin).2] with A heq hA hn
    rw [heq]
    obtain ⟨b,_,_,hb⟩ := hA hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  obtain ⟨U,hU,hu⟩ := mem_comap.mp nz
  refine ⟨U,hU,_,rankChiShort W p.val d,?_⟩
  intro A hn ha hq
  have ne : q A ≠ 0 := hu ha hn
  exact ⟨ne,hq ne⟩
#print axioms rankChiNeighborhood
end Q484.Height
