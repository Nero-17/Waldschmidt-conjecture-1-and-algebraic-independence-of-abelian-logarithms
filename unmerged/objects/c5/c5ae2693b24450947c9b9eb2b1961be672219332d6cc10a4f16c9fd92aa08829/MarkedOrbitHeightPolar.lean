import Q484.HeightFull.RankStop63JointAt
namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
local instance orbitPolarPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
theorem markedOrbitHeightPolar {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [top : ∀ w, TopologicalSpace (bernardiFibre W w)] [IsTopologicalAddGroup (bernardiFibre W p)]
    [CompactSpace (bernardiFibre W p)] [T2Space (bernardiFibre W p)]
    [TotallyDisconnectedSpace (bernardiFibre W p)]
    (topology : ∀ w, top w = rankProjectiveTopology W w)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A))
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hl : NormalizedLog p.val (RingHom.id ℚ_[p.val]) l)
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m → ∀ j : PairIndex I,
      let X := m • P j.val.1
      let Y := m • P j.val.2
      let den := fun Z : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX Z).den : ℚ_[p.val])
      let σ := fun Z => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R +
        C ((W.b₂ : ℚ_[p.val])/12)) (q Z)
      (m : ℚ_[p.val])^2 * heightPolar h (P j.val.1) (P j.val.2) =
        bernardiLogValue l ((den (X+Y)/(den X*den Y))/(σ (X+Y)/(σ X*σ Y))) -
          ((W.b₂ : ℚ_[p.val])/12) * q X * q Y := by
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W topology p
  have origin := bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift
  have hq : Tendsto q (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) :=
    ((bernardi_actual_log W p.val d origin).1.comp (show Tendsto (bernardiActualPoint W p.val)
      (comap (bernardiActualPoint W p.val) (𝓝 0)) (𝓝 0) from tendsto_comap)).congr'
        (eq.mono fun _ he => he.symm)
  have nz : ∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0), A ≠ 0 → q A ≠ 0 := by
    filter_upwards [eq,(bernardi_actual_log W p.val d origin).2] with A heq hA hn
    rw [heq]
    obtain ⟨b,_,_,hb⟩ := hA hn
    intro hzero
    rw [hzero,BernardiAnalytic.zero_w,zero_mul] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  obtain ⟨n,hn,all⟩ := bernardi_sigma_grid_formula ℚ p.val (bernardiActualPoint W p.val)
    (bernardiUpperLog l) (bernardiUpperLog_mul l) (bernardiUpperLog_exp p.val l hl)
    bernardiX h q (bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _)
    (by change algebraMap ℚ ℚ_[p.val] 0 = 0; exact map_zero _) hh hq nz W.b₂ P
    (fun m hm i j => ⟨cm_point_free free i m hm, cm_point_sum_free free i j m hm⟩)
  refine ⟨n,hn,?_⟩
  intro m hm hd j
  have ratio (a b c u v w : ℚ_[p.val]) :
      a*u*v/(b*c*w) = (a/(b*c))/(w/(u*v)) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simpa only [bernardiGridHeight_apply,map_pow,map_natCast,map_intCast,map_div₀,map_ofNat,
    bernardiGridMark,zero_mul,add_zero,sub_zero,smul_add,ratio,map_nsmul,nsmul_eq_mul]
    using! all m hm hd (fun _ => 0) j

#print axioms markedOrbitHeightPolar
end Q484.Height
