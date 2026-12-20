import Q484.HeightFull.RankStopWaveFinishTorSmall
import Q484.HeightFull.RankStopWaveFinishGeometry
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankWaveFinishMultiplesPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open Q484.HeightDisk
theorem rankStopWaveFinishMultiples [Nonempty I]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (addition : rankAdditionSource) [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (globalLog : ∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
      q = L.comp (bernardiActualPoint W p.val))
    {U : Set (bernardiFibre W p)} {V : Set ℚ_[p.val]}
    (hU : U ∈ 𝓝 0) (hV : V ∈ 𝓝 0)
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation) (dlmf : DlmfZetaPrime) :
    RankStopWaveFinishGeometry W p hW q P U V R l data →
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p.val R₀ l q P m) := by
  intro geometry R₀
  let f := rankFrameImage W hW L
  unfold RankStopWaveFinishGeometry at geometry
  dsimp only at geometry
  obtain ⟨N,hN,deliver⟩ := geometry
  obtain ⟨Z,hZ,zsmall⟩ := rankStopWaveFinishSmall W topology hW addition p
  obtain ⟨U',hu,V',hv,hchi⟩ := rankChiNeighborhood W p topology d q eq
  have hΩ := data.chartOmega legendre (classicalZetaDerivative_of_dlmf dlmf)
    hζ (fun z _ => congrFun hX z) horient
  obtain ⟨n,hn,loc⟩ := markedOrbitLocalMatched W p hW topology d q eq P free
  obtain ⟨b,hb,tiny⟩ := rankStopWaveFinishTorSmall W p hW topology d q eq l hl h hh P free
  obtain ⟨k,hk,dv,all⟩ := rank63FrameChoice W p q P free globalLog (inter_mem hU hu)
    (inter_mem hV hv) f (rankFrameImage_injective W hW L) (b*(n*(N*Z))) (Nat.mul_pos hb (Nat.mul_pos hn (Nat.mul_pos hN hZ)))
  refine ⟨k,by omega,?_⟩
  intro m hm₀ hkm
  have hm := hk.trans (Nat.le_of_dvd hm₀ hkm)
  have hdb := dvd_trans dv hkm
  have hd := dvd_trans (dvd_mul_left (n*(N*Z)) b) hdb
  have hNZ := dvd_trans (dvd_mul_left (N*Z) n) hd
  obtain ⟨zs,zn⟩ := zsmall m (dvd_trans (dvd_mul_left Z N) hNZ) P (fun i => cm_point_free free i m hm₀)
  obtain ⟨S,D,hS,hD,hs,hΘ,hsmall,hunit,hcast⟩ :=
    loc m (by omega) (dvd_trans (dvd_mul_right n (N*Z)) hd)
  obtain ⟨small,ind,coords⟩ := all m hm₀ hkm
  refine rank63Batch.ofStopPickedGeometryAt _ _ (twistPeriods data.Λ data.quasi)
    p.val _ ?_ ?_
  · rw [twist_det _ hΩ,twistTau]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  · intro inst poly hpoly hz a ha r hr coeff Φ read
    have run := deliver m hm (dvd_trans (dvd_mul_right N Z) hNZ) zs zn (fun a ha => ⟨(small a ha).1.1,(small a ha).2.1⟩)
      (fun a ha hn => hchi _ hn (small a ha).1.2 (small a ha).2.2) ind coords
      S D hS hD hs hΘ hsmall hunit hcast (tiny m hm₀ (dvd_trans (dvd_mul_right b (n*(N*Z))) hdb))
    obtain ⟨ε,z,t,gamma₀,rest⟩ := run poly hpoly hz a ha r hr coeff read
    exact ⟨ε,twistLiftColumns z t,gamma₀,rest⟩
#print axioms rankStopWaveFinishMultiples

end Q484.Height
