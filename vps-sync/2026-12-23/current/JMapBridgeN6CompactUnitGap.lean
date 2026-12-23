import Mathlib

open Filter Topology
namespace Q484.PackSeven

/- N6Kodaira, TeX 854. For the gap argument of n6RegularizedJetOperator
use the finite section span L and the derivative component of n6GraphPairMap
for D. Supply Rellich compactness and identify zero-derivative limits with
sections. Apply the estimate to the residual after subtracting a lift of
the orthogonal projection, whose derivative must vanish. -/
theorem n6CompactUnitGap
    {E U H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : E →ₗᵢ[ℝ] U) (D : E →ₗ[ℝ] H) (L : Submodule ℝ U)
    (compact : IsCompact (closure (ι '' {u : E | ‖u‖ = 1 ∧ ι u ∈ Lᗮ ∧ ‖D u‖ ≤ 1})))
    (kernel : ∀ (u : ℕ → E) (x : U),
      (∀ n, ‖u n‖ = 1 ∧ ι (u n) ∈ Lᗮ ∧ ‖D (u n)‖ ≤ 1) →
      Tendsto (fun n => ι (u n)) atTop (𝓝 x) →
      Tendsto (fun n => D (u n)) atTop (𝓝 0) → x ∈ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E, ι u ∈ Lᗮ → ‖ι u‖ ≤ C * ‖D u‖ := by
  by_contra! fail
  have step (n : ℕ) : ∃ u : E, ‖u‖ = 1 ∧ ι u ∈ Lᗮ ∧ ‖D u‖ < 1 / ((n:ℝ) + 1) := by
    have hn : 0 < (n:ℝ) + 1 := by positivity
    obtain ⟨v,hv,bad⟩ := fail ((n:ℝ) + 1) hn
    rw [ι.norm_map] at bad
    have pos : 0 < ‖v‖ := lt_of_le_of_lt (mul_nonneg hn.le (norm_nonneg _)) bad
    refine ⟨‖v‖⁻¹ • v,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    · rw [map_smul]
      exact (Lᗮ).smul_mem _ hv
    · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
        ← div_eq_inv_mul,div_lt_div_iff₀ pos hn,one_mul,mul_comm]
      exact bad
  choose u hu using step
  have admissible (n : ℕ) : ‖u n‖ = 1 ∧ ι (u n) ∈ Lᗮ ∧ ‖D (u n)‖ ≤ 1 :=
    ⟨(hu n).1,(hu n).2.1,(hu n).2.2.le.trans
      (div_le_self zero_le_one (by simp))⟩
  have vanish : Tendsto (fun n => D (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun n => (hu n).2.2.le)
  obtain ⟨x,_,φ,hφ,hx⟩ := compact.tendsto_subseq (x := fun n => ι (u n))
    (fun n => subset_closure ⟨u n,admissible n,rfl⟩)
  have hL := kernel (u ∘ φ) x (fun n => admissible (φ n)) hx (vanish.comp hφ.tendsto_atTop)
  have hperp : x ∈ Lᗮ := L.isClosed_orthogonal.mem_of_tendsto hx
    (Eventually.of_forall fun n => (hu (φ n)).2.1)
  have hzero : x = 0 := by
    have hmem : x ∈ L ⊓ Lᗮ := ⟨hL,hperp⟩
    rwa [L.inf_orthogonal_eq_bot,Submodule.mem_bot] at hmem
  have hone : ‖x‖ = 1 := by
    have hconst : Tendsto (fun n => ‖ι (u (φ n))‖) atTop (𝓝 (1 : ℝ)) := by
      simp only [ι.norm_map,show ∀ n, ‖u n‖ = 1 from fun n => (hu n).1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hx.norm hconst
  rw [hzero,norm_zero] at hone
  exact zero_ne_one hone

#print axioms n6CompactUnitGap
end Q484.PackSeven
