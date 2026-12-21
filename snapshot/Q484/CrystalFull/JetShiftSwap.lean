import Mathlib

namespace Q484.CrystalFull
open Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftSwap_summable (f : ℕ → ℕ → K) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ D n : ℕ, ‖f D n‖ ≤ if n ≤ D then q*((D:ℝ)+1)*r^D else 0) :
    Summable (fun p : ℕ × ℕ => f p.1 p.2) := by
  have hlim : Tendsto (fun n : ℕ => q*((n:ℝ)+1)*r^n) atTop (𝓝 0) := by
    simpa only [mul_assoc,add_mul,one_mul,zero_add,add_zero,mul_zero] using
      ((tendsto_self_mul_const_pow_of_lt_one hr hr').add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')).const_mul q
  have hmax : Tendsto (fun p : ℕ × ℕ => max p.1 p.2) cofinite atTop := by
    apply tendsto_atTop.2
    intro n
    apply eventually_cofinite.mpr
    refine ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset ?_
    rintro ⟨i,j⟩ h
    exact max_lt_iff.mp (lt_of_not_ge h)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (hlim.comp hmax)
  rintro ⟨D,n⟩
  change ‖f D n‖ ≤ q*((max D n : ℕ) + (1:ℝ))*r^(max D n)
  refine (hf D n).trans ?_
  split
  · rename_i h
    rw [max_eq_left h]
  · positivity

theorem jetShiftSwap (f : ℕ → ℕ → K) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ D n : ℕ, ‖f D n‖ ≤ if n ≤ D then q*((D:ℝ)+1)*r^D else 0) :
    (∑' n, ∑' D, f D n) = ∑' D, ∑' n, f D n := by
  let g : ℕ × ℕ → K := fun p => f p.1 p.2
  let e := Equiv.prodComm ℕ ℕ
  have hg : Summable g := jetShiftSwap_summable f hq hr hr' hf
  have hs : Summable (fun p => g (e p)) := e.summable_iff.mpr hg
  exact hs.tsum_prod.symm.trans ((e.tsum_eq g).trans hg.tsum_prod)

end Q484.CrystalFull
