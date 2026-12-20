import Q484.Signed.CMSumChart
import Q484.SignedFull.CMGridCross45

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {E : WeierstrassCurve K} {v : PowerSeries K}

theorem cmGridCrossMultiple46 (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) {ι : Type*} [Finite ι]
    (P : ι → E.toAffine.Point) (q : ι → K)
    (n : ℕ) (hn : 0 < n)
    (pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ i, d.atPoint ((m : K)*q i) (m • P i))
    (ray : ∀ i j, q i ≠ q j → q i + q j ≠ 0 →
      ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A B, d.atPoint (z*q i) A → d.atPoint (z*q j) B →
        d.atPoint (z*(q i+q j)) (A+B)) :
    ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      ∀ i j, q i + q j ≠ 0 → ‖cmFibreS E (m • P i + m • P j) /
        ((m : K)*q i + (m : K)*q j)‖ = 1 := by
  obtain ⟨N,hN,hnN,atSum⟩ := cm_sum_chart p d P q n hn pts ray
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (cmGridCrossFamily45 p d q)
  have hp : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).eventually
    (Metric.ball_mem_nhds (0 : K) hr)).exists
  rw [dist_zero_right] at hk
  refine ⟨N*p^k,Nat.mul_pos hN (pow_pos (Fact.out : p.Prime).pos _),hnN.trans (dvd_mul_right _ _),?_⟩
  intro m hm hd i j hsum
  have hsmall : (m : K) ∈ Metric.ball (0 : K) r := by
    rw [Metric.mem_ball,dist_zero_right]
    obtain ⟨a,ha⟩ := dvd_trans (dvd_mul_left (p^k) N) hd
    rw [ha,Nat.cast_mul,Nat.cast_pow,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)) hk
  have atPair := atSum m hm ((dvd_mul_right _ _).trans hd) i j hsum
  rw [smul_add] at atPair
  exact ball hsmall i j (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hsum) _ _ atPair

#print axioms cmGridCrossMultiple46
end Q484.Signed