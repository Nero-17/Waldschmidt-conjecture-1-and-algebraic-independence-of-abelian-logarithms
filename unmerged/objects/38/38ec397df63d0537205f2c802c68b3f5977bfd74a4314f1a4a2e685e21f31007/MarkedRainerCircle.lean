import Q484.HeightComplex.MarkedRainer
namespace Q484.Height.FW
open Filter Topology Metric

theorem markedRainerCircle : RainerCircle := by
  intro H x r hr ha
  apply res_eq_of_eventually
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with s hs hsr
  have hpos : 0 < s := hs
  have he : circleIntegral H x r = circleIntegral H x s := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hpos hsr.le Set.countable_empty
    · intro t ht
      exact (ha t (fun e => ht.2 (by rw [e]; exact mem_ball_self hpos))
        (mem_closedBall_iff_norm.mp ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      exact (ha t (fun e => ht.1.2 (by rw [e]; exact mem_closedBall_self hpos.le))
        (mem_ball_iff_norm.mp ht.1.1).le).differentiableAt
  rw [he]

theorem torusResidues_of_rainerTotal {P : Periods} (ht : RainerTotal P) :
    TorusResidues P :=
  torusResidues_of_rainer ht markedRainerCircle

#print axioms torusResidues_of_rainerTotal
end Q484.Height.FW
