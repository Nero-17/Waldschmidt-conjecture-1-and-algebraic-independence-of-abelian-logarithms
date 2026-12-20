import Q484.HeightFull.RankFineLimit
namespace Q484.Height
open Filter Topology
variable (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X] [TopologicalSpace X]
  [CompactSpace X] (f : X →+ ℚ_[p]) (hf : Continuous f)

include hf in
theorem rankFineCoreLog : rankFineCore p X ≤ f.ker := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  intro x hx
  change f x = 0
  by_contra h
  have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
      (Padic.norm_p_lt_one (p := p))).mul_const C
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr h))).exists
  obtain ⟨y,hy⟩ := AddSubgroup.mem_iInf.mp hx n
  change p^n • y = x at hy
  rw [← hy,map_nsmul,nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow] at hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hC y (Set.mem_univ _)) (by positivity))) hn

noncomputable def rankFineLimitLog : rankFineLimit p X →+ ℚ_[p] :=
  QuotientAddGroup.lift _ f (rankFineCoreLog p X f hf)

theorem rankFineLimitLogApply (x : X) :
    rankFineLimitLog p X f hf (rankFineLimitMap p X x) = f x := rfl

theorem rankFineLimitLogBound : ∃ C : ℝ, ∀ x, ‖rankFineLimitLog p X f hf x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := rankFineLimitSurjective p X x
  exact hC y (Set.mem_univ _)
end Q484.Height
#print axioms Q484.Height.rankFineLimitLogBound
