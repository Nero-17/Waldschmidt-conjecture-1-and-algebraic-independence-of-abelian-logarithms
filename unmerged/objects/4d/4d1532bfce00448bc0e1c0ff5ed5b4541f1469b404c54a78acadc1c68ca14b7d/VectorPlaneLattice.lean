import Q484.HeightFull.VectorPlaneParity
import Mathlib.NumberTheory.DiophantineApproximation.Basic
namespace Q484.HeightFull
open Q484.Height Filter Topology
set_option maxHeartbeats 1800000

theorem vectorPlaneLattice {G : Type*} [AddCommGroup G] (l : ℂ →+ G)
    {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (inj : Function.Injective periods)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) :
    ∃ L : PeriodPair, ∀ z, l z = 0 ↔ z ∈ L.lattice := by
  let a := periods (1,0)
  let b := periods (0,1)
  have hb : b ≠ 0 := by
    intro e
    have eq := inj (e.trans (map_zero periods).symm)
    exact one_ne_zero (congrArg Prod.snd eq)
  have decomp (m n : ℤ) : periods (m,n) = (m : ℂ)*a + (n : ℂ)*b := by
    have e : (m,n) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by
      ext <;> simp
    rw [e,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  have regular : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S z ≠ 0 := by
    have hd : HasDerivAt S 1 0 := h.one ▸ (h.diff 0).hasDerivAt
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hd).eventually_ne one_ne_zero] with z hz
    intro e
    exact hz (by simp [slope_def_field,h.zero,e])
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp regular)
  have hi : LinearIndependent ℝ ![a,b] := by
    refine linearIndependent_fin2.mpr ⟨hb,?_⟩
    intro r hr
    change r • b = a at hr
    obtain ⟨n,hn⟩ := exists_nat_gt (‖b‖ / ε)
    have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (by positivity) hn : (0:ℝ) < n)
    obtain ⟨j,k,hk,_,hk'⟩ := Real.exists_int_int_abs_mul_sub_le r hn'
    have nz : periods (k,-j) ≠ 0 := by
      intro e
      exact hk.ne' (congrArg Prod.fst (inj (e.trans (map_zero periods).symm)))
    have eq : periods (k,-j) = ((k : ℝ)*r-j) • b := by
      rw [decomp,← hr,Complex.real_smul,Complex.real_smul]
      push_cast
      ring
    have bound : periods (k,-j) ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball,dist_zero_right,eq,norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hk' (norm_nonneg b)).trans_lt ?_
      rw [one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hε).mp hn]
    exact small bound nz ((zeroes _).mpr ((exactness _).mpr ⟨_,rfl⟩))
  refine ⟨⟨a,b,hi⟩,fun z => ?_⟩
  rw [exactness,PeriodPair.mem_lattice]
  constructor
  · rintro ⟨⟨m,n⟩,rfl⟩
    exact ⟨m,n,(decomp m n).symm⟩
  · rintro ⟨m,n,eq⟩
    exact ⟨(m,n),(decomp m n).trans eq⟩

#print axioms vectorPlaneLattice
end Q484.HeightFull
