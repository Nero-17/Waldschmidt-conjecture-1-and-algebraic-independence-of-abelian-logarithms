import Q484.SingleCrystal.ChainResidueZero
import Q484.SingleCrystal.ChainResidueRepresentatives
import Q484.SingleCrystal.ChainResidueSum
import Q484.SingleCrystal.ChainResidueDensity
import Q484.SingleCrystal.ChainResidueRadius
import Q484.SingleCrystal.ChainResiduePatchDiff

namespace Q484.Height.FW
open Metric Set Q484.SingleCrystal
open scoped Classical
set_option maxHeartbeats 1800000

/-- Cut off the singularities inside one period cell. Opposite edges cancel,
while each annulus contributes exactly twice pi times its residue. -/
theorem chainRainerCompact (P : Periods) : RainerCompact P := by
  intro U H pair reg per
  obtain ⟨a,b,V,eq,inside,free⟩ := chainResidueRepresentatives pair per
  rw [eq]
  have op : IsOpen (residueDomain P a b) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (residueCoord P).continuous
  obtain ⟨R,hR,sub,sep⟩ := chainResidueRadius V _ op inside
  obtain ⟨χ,hc,hz,ho,hi⟩ := chainResidueCutoff hR
  have ha (x : ℂ) (hx : x ∈ V) (z : ℂ) (hn : 0 < ‖z-x‖) (hr : ‖z-x‖ < 2*R) :
      AnalyticAt ℂ H z := by
    have hm : z ∈ residueDomain P a b := sub x hx (mem_ball_iff_norm.mpr hr)
    apply reg z
    apply free z (Ioo_subset_Icc_self hm.1) (Ioo_subset_Icc_self hm.2)
    intro hv
    have hne := sub_ne_zero.mp (norm_pos_iff.mp hn)
    linarith [sep z hv x hx hne]
  apply chainResidueSum V _ χ H R hR hc hz ho sub ha
    (fun x hx => chainResidueDensity hR hc hz ho hi (ha x hx))
  apply chainResidueZero a b V (residuePatch V χ H)
    (fun z => ∑ x ∈ V, residueDensity χ H x z) per inside free
  · intro z hout
    apply Filter.EventuallyEq.eq_of_nhds
    apply residuePatch_far H ho
    intro x hx
    by_contra! le
    exact hout (sub x hx (mem_ball_iff_norm.mpr (by linarith)))
  · exact continuous_finsetSum V (fun x hx => (residueDensity_support hR hc hz ho (ha x hx)).1)
  · intro z hx hy
    exact chainResiduePatchDiff V H R χ hR hc hz ho sep ha z (fun hn => reg z (free z hx hy hn))
#print axioms chainRainerCompact
end Q484.Height.FW
