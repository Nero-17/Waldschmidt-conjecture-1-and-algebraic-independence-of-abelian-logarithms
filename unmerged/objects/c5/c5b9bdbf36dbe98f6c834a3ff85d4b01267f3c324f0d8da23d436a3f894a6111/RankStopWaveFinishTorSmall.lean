import Q484.HeightFull.MarkedOrbitHeightPolar
import Q484.HeightFull.MarkedOrbitLocalMatched
import Q484.HeightFull.RankStopWaveFinishTorFrame

namespace Q484.Height
open Filter Topology PowerSeries Q484.Signed Q484.Mixed Q484.Crystal Q484.HeightGrid Q484.HeightFull
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
local instance torSmallPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem torSmallScale {J : Type} [Finite J] (p : Nat.Primes) (a : J → ℚ_[p.val]) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, k ∣ n → ∀ j, ‖(n : ℚ_[p.val]) * a j‖ ≤ ((p.val:ℝ)^39)⁻¹ := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p.val:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hp)
  have hall : ∀ᶠ r : ℕ in atTop, ∀ j, ((p.val:ℝ)⁻¹)^r * ‖a j‖ ≤ ((p.val:ℝ)^39)⁻¹ := by
    apply eventually_all.mpr
    intro j
    have ht := hlim.mul_const ‖a j‖
    rw [zero_mul] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  obtain ⟨r,hr⟩ := hall.exists
  refine ⟨p.val^r,pow_pos p.property.pos _,?_⟩
  rintro n ⟨b,rfl⟩ j
  rw [Nat.cast_mul,Nat.cast_pow,norm_mul,norm_mul,norm_pow,Padic.norm_p]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p.val] b)) (norm_nonneg _)).trans (hr j)

theorem rankStopWaveFinishTorSmallCore {I : Type} [LinearOrder I] [Fintype I]

    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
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
    (tiny : ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n → ∀ i,
      ‖cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val]))
        (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q (n • P i)) -
        1 / (markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ)) (n • P i) : ℚ_[p.val])‖ ≤
        ((p.val:ℝ)^39)⁻¹) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n → ∀ j,
      ‖rank63Frame W p.val (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) l q P n (.inl j)‖ ≤
        ((p.val:ℝ)^39)⁻¹ := by
  let r := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
  let C₀ := fun j : PairIndex I => heightPolar h (P j.val.1) (P j.val.2) +
    ((W.b₂ : ℚ_[p.val])/12) * q (P j.val.1) * q (P j.val.2)
  obtain ⟨a,ha,ha'⟩ := torSmallScale p (fun i => q (P i))
  obtain ⟨b,hb,hb'⟩ := torSmallScale p C₀
  obtain ⟨c,hc,hc'⟩ := tiny
  obtain ⟨k,hk,hk'⟩ := markedOrbitHeightPolar W p topology d q eq l hl h hh P free
  obtain ⟨v,hv,hv'⟩ := markedOrbitLocalMatched W p hW topology d q eq P free
  refine ⟨a*(b*(c*(k*v))),by positivity,?_⟩
  intro n hn hd
  have divs (x y : ℕ) (hxy : x*y ∣ n) : x ∣ n ∧ y ∣ n :=
    ⟨dvd_trans (dvd_mul_right x y) hxy,dvd_trans (dvd_mul_left y x) hxy⟩
  obtain ⟨da,db'⟩ := divs _ _ hd
  obtain ⟨db,dc'⟩ := divs _ _ db'
  obtain ⟨dc,dk'⟩ := divs _ _ dc'
  obtain ⟨dk,dv⟩ := divs _ _ dk'
  obtain ⟨S,D,_,hD,_⟩ := hv' n hn dv
  obtain ⟨hq,ht,_,hz⟩ := rankStopWaveFinishTorFrame W p.val r l q P n D hD
  have hq' (i : I) : ‖q (n • P i)‖ ≤ ((p.val:ℝ)^39)⁻¹ := by
    rw [map_nsmul,nsmul_eq_mul]
    exact ha' n da i
  rintro (⟨i,u⟩|j)
  · fin_cases u
    · exact (congrArg norm (hq i)).trans_le (hq' i)
    · exact (congrArg norm (ht i)).trans_le (hc' n hn dc i)
  · rw [hz]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · have hp := hk' n hn dk j
      dsimp only at hp
      rw [hD]
      simp only [orbitDRatio,orbitΘ,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,← map_add]
      rw [show bernardiUpperLog l = bernardiLogValue l from rfl,← eq_sub_iff_add_eq.mp hp]
      have bound := hb' n db j
      have small := mul_le_of_le_one_left (norm_nonneg ((n : ℚ_[p.val]) * C₀ j))
        (IsUltrametricDist.norm_natCast_le_one ℚ_[p.val] n)
      rw [← norm_mul] at small
      apply le_trans _ (small.trans bound)
      apply le_of_eq
      congr 1
      simp only [C₀,map_nsmul,nsmul_eq_mul]
      ring
    · unfold orbitTq
      rw [norm_mul]
      have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hq' j.val.2).trans
        (inv_le_one_of_one_le₀ (one_le_pow₀ hp)))).trans (hc' n hn dc j.val.1)

#print axioms rankStopWaveFinishTorSmallCore
end Q484.Height

