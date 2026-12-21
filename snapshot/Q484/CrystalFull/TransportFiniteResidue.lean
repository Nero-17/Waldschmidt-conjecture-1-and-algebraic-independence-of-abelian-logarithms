import Q484.CrystalFull.JetModelBall

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Metric

theorem transport_finite_residue (p : ℕ) [Fact p.Prime] (D : Type*) [NormedField D]
    [IsUltrametricDist D] [NormedAlgebra ℚ_[p] D] [FiniteDimensional ℚ_[p] D] :
    Finite (ResidueField (traceTransportBall D)) ∧
      CharP (ResidueField (traceTransportBall D)) p := by
  classical
  constructor
  · letI : ProperSpace D := FiniteDimensional.proper ℚ_[p] D
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : D) 1).elim_finite_subcover
      (fun x : traceTransportBall D => ball (x : D) 1) (fun _ => isOpen_ball) (by
        intro x hx
        have h : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx
        exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,mem_ball_self one_pos⟩)
    refine Finite.of_surjective (fun x : ↥s => residue (traceTransportBall D) x.val) ?_
    intro z
    obtain ⟨x,rfl⟩ := residue_surjective z
    have hx : (x : D) ∈ closedBall (0 : D) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact x.property
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine ⟨⟨y,hy⟩,((jetModelBall_residue_eq_iff x y).mpr ?_).symm⟩
    simpa only [mem_ball,dist_eq_norm] using hxy
  · have small : ‖(p:D)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] D),norm_algebraMap,norm_one,mul_one]
      exact Padic.norm_p_lt_one
    have hz : (p : ResidueField (traceTransportBall D)) = 0 := by
      rw [← map_natCast (residue (traceTransportBall D)),jetModelBall_residue_zero_iff]
      simpa using small
    rw [← CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz]
    exact ringChar.charP _

#print axioms transport_finite_residue
end Q484.CrystalFull
