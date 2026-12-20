import Q484.Perimeter.UniformSteiner

open Filter
open scoped Topology

namespace Q484.Crystal.NeroFirstCopy

set_option maxRecDepth 8192 in
theorem chain_rho_eventually_le_two_thirds {ι : Type*} {l : Filter ι}
    (ρ U : ι → ℝ) (hU : Tendsto U l atTop)
    (hρ : Tendsto (fun i => ρ i * U i ^ 101) l (𝓝 0)) :
    ∀ᶠ i in l, ρ i ≤ 2 / 3 := by
  filter_upwards [hU.eventually (eventually_ge_atTop (1 : ℝ)),
    hρ.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num))] with i hi hsmall
  change ρ i * U i ^ 101 < 2 / 3 at hsmall
  by_cases h : 0 ≤ ρ i
  · exact le_trans (le_mul_of_one_le_right h (one_le_pow₀ hi)) hsmall.le
  · exact (lt_of_not_ge h).le.trans (by norm_num)

end Q484.Crystal.NeroFirstCopy
