import Q484.HeightFull.RankAnalyticPeriodPole
import Q484.HeightFull.RankAnalyticPeriodEquation
import Q484.HeightFull.RankAnalyticPole
import Q484.HeightFull.RankAnalyticWeierstrass
import Q484.HeightFull.RankAnalyticNormalized
import Q484.HeightFull.RankLocalLaw
import Q484.HeightFull.RankLocalPrimitive
import Q484.HeightFull.RankAnalyticSigma
import Q484.HeightFull.RankAnalyticChart
import Q484.HeightFull.RankAnalyticExp
import Q484.HeightFull.RankAnalyticLift
import Q484.HeightFull.RankGlobalRegulator
namespace Q484.Height
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
local instance classicalRegulatorPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Nonempty I]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem rank_classical_regulator (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [top : ∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (topology : ∀ q, top q = rankProjectiveTopology W q)
    (u : ℚ_[p.val] → bernardiFibre W p)
    (w log root : ℚ_[p.val] → ℚ_[p.val])
    (param :
      let t := fun A => -(bernardiActualX W p.val A / bernardiActualY W p.val A)
      Tendsto u (𝓝 0) (𝓝 0) ∧ (∀ᶠ A in 𝓝 0, u (t A) = A) ∧
      (∀ᶠ z in 𝓝 0, t (u z) = z) ∧
      (∀ᶠ z in 𝓝 0, w z = -(bernardiActualY W p.val (u z))⁻¹) ∧
      AnalyticAt ℚ_[p.val] w 0 ∧ w 0 = 0)
    (primitive :
      let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])
      let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
        (bernardiActualY W p.val A)
      AnalyticAt ℚ_[p.val] log 0 ∧ log 0 = 0 ∧ Tendsto root (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, root t = t^3 + E.a₂*t^2*root t + E.a₄*t*root t^2 + E.a₆*root t^3) ∧
      (∀ᶠ t in 𝓝 0, deriv log t * (1-E.a₂*t^2-2*E.a₄*t*root t-3*E.a₆*(root t)^2) = 1) ∧
      (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        log (T (z.1 + z.2)) = log (T z.1) + log (T z.2)))
    (L : PeriodPair) (h2 : L.g₂ = (W.c₄ : ℂ)/12) (h3 : L.g₃ = (W.c₆ : ℂ)/216)
    {σ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods σ periods quasi)
    (odd : ∀ z, σ (-z) = -σ z)
    (zeros : ∀ z, σ z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (basis : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = basis i) :
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      ((∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
        let s := fun i => ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
          (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p.val])
        let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
          ((m : ℚ_[p.val]) * q (P i))
        let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
        AlgebraicIndependent ℚ (projectMarks x)) →
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        RankRegulatorStatement F T P q h) := by
  obtain ⟨R,⟨d⟩⟩ := bernardi_chart_exists W
  have lift := rankAnalyticLift W topology
  obtain ⟨x,y,z,cx,cy,cz,hx0,hy0,hz0,hlift⟩ := lift p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx0 hy0 hz0 hlift
  obtain ⟨hu,hut,htu,wy,hw,hw0⟩ := param
  obtain ⟨hl,hz,cr,hr,hdr,add⟩ := primitive
  obtain ⟨v,law,localParam,ll⟩ := rankLocalLaw W p origin u w log hu hut htu wy hw hw0 add
  obtain ⟨cu,tu,ut,hF⟩ := localParam
  obtain ⟨e,hmap,hadd,ht⟩ := rankAnalyticExp W p d origin v law cu tu ut hF
    (ll d (rankLocalPrimitive (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d) log hl hz root cr hr hdr))
  obtain ⟨he,hd⟩ := rankAnalyticPeriodEquation W L h2 h3
  obtain ⟨U,hu,hu0,hx⟩ := rankAnalyticPeriodPole L
  obtain ⟨V,hv,hv0,hy⟩ := rankAnalyticPole L.weierstrassP L.derivWeierstrassP U hu hu0 hx hd
  obtain ⟨chart,hc⟩ := rankComplexChart W L.weierstrassP L.derivWeierstrassP U V hu hv hv0 hx hy hd
    (rankAnalyticWeierstrass W L.weierstrassP L.derivWeierstrassP he)
  obtain ⟨S,g,cg,dg,hf,hdf,curv,fw⟩ := rankAnalyticNormalized W chart h L odd zeros lat hc
  refine ⟨e,hmap,hadd,?_⟩
  exact actual_rank_global_regulator W p hW lift e hmap hadd
    (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)) ht chart g cg dg S (deriv S) hf hdf curv fw P basis hp

end Q484.Height
#print axioms Q484.Height.rank_classical_regulator


