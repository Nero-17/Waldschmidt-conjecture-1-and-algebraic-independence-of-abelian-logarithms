import Mathlib
namespace Q484.HeightFull
open Filter Topology
theorem markedOrbitLocalContinuous (p : ℕ) [hp : Fact p.Prime]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G]
    (idx : ∀ n : ℕ, 0 < n → Finite (G ⧸ (nsmulAddMonoidHom (α:=G) n).range))
    (log : G →+ ℚ_[p]) (m : ℕ) (hm : 0 < m) (C : ℝ)
    (bound : ∀ x, ‖log (m • x)‖ ≤ C) : Continuous log := by
  apply continuous_of_continuousAt_zero log
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
      (Padic.norm_p_lt_one (p := p))).mul_const C
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let f := nsmulAddMonoidHom (α:=G) (p^n * m)
  letI : Finite (G ⧸ f.range) := idx _ (Nat.mul_pos (pow_pos hp.out.pos _) hm)
  letI : f.range.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr
    (show Nat.card (G ⧸ f.range) ≠ 0 from Nat.card_pos.ne')
  have hf : Continuous f := by
    change Continuous (fun x : G => (p^n * m) • x)
    fun_prop
  have ho : IsOpen (f.range : Set G) :=
    by
      apply AddSubgroup.isOpen_of_isClosed_of_finiteIndex
      exact (isCompact_range hf).isClosed
  filter_upwards [ho.mem_nhds f.range.zero_mem] with x hx
  obtain ⟨y,rfl⟩ := hx
  rw [map_zero,dist_zero_right]
  change ‖log ((p^n * m) • y)‖ < ε
  rw [mul_smul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound y) (by positivity)) hn

#print axioms markedOrbitLocalContinuous
end Q484.HeightFull
