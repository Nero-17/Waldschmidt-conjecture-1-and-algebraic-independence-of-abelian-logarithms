import Q484.HeightComplex.RankChiNeighborhood
import Q484.HeightFull.MarkedOrbitLocalNear
namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed
open scoped Classical
local instance markedOrbitChiPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem markedOrbitChiNear (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ q, TopologicalSpace (bernardiFibre W q)]
    [IsTopologicalAddGroup (bernardiFibre W p)] [CompactSpace (bernardiFibre W p)]
    [T2Space (bernardiFibre W p)] [TotallyDisconnectedSpace (bernardiFibre W p)]
    (topology : ∀ q, top q = rankProjectiveTopology W q)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) :
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + C ((W.b₂ : ℚ_[p.val])/12)
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, k ∣ m → ∀ A : (W.map (Int.castRingHom ℚ)).Point,
      m • A ≠ 0 → q (m • A) ≠ 0 ∧ bernardiSum short (q (m • A)) ≠ 0 ∧
      cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • A)) =
        (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * (q (m • A))^n) /
          bernardiSum short (q (m • A)) := by
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W topology p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  have loc : Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hQ : Tendsto q (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) :=
    ((bernardi_actual_log W p.val d origin).1.comp loc).congr' (EventuallyEq.symm eq)
  obtain ⟨U,hU,V,hV,law⟩ := rankChiNeighborhood W p topology d q eq
  obtain ⟨k,hk,near⟩ := markedOrbitLocalNear (bernardiActualPoint W p.val)
    ((loc.eventually (eventually_mem_set.mpr hU)).and (hQ.eventually (eventually_mem_set.mpr hV)))
  refine ⟨k,hk,?_⟩
  rintro m ⟨n,rfl⟩ A hn
  rw [mul_smul] at hn ⊢
  exact law _ hn (near (n • A)).1 (near (n • A)).2
#print axioms markedOrbitChiNear
end Q484.Height
