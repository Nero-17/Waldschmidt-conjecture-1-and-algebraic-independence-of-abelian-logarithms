import Q484.Readout.ConstantDen
import Q484.Local.LiftEnvelope

namespace Q484.Height
open NumberField Q484.Local Q484.Smooth MvPolynomial Filter
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem fixedW_envelope {σ K : Type} [Fintype σ] [Field K] [NumberField K] {d : ℕ}
    (W : Fin d → σ → MvPolynomial σ K) :
    ∃ (e c : ℕ) (G : ℝ), 0 < c ∧ 0 ≤ G ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let V := fun i j => MvPolynomial.map (algebraMap K F) (W i j)
      (∀ i j, (V i j).totalDegree ≤ e) ∧
      jointEnvelope (K := F) (fun z => ∃ i j m, (V i j).coeff m = z) G ∧
      (∀ (ψ : F →+* ℂ) i j m, ‖ψ ((V i j).coeff m)‖ ≤ Real.exp G) ∧
      (∀ i j m, IdealClears (Ideal.span {(c : 𝓞 F)}) ((V i j).coeff m)) := by
  let P := fun a : Fin d × σ => W a.1 a.2
  obtain ⟨c,hc,hden⟩ := Q484.Readout.constantDen P
  have harch : ∀ᶠ b : ℕ in atTop, ∀ a : Fin d × σ, ∀ m : ↥(P a).support,
      ∀ ψ : K →ₐ[ℚ] ℂ, ‖ψ ((P a).coeff m.val)‖ ≤ (b:ℝ) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro ψ
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  obtain ⟨b,hb⟩ := harch.exists
  have hc' : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  have hb' := Real.log_nonneg (le_max_left (1:ℝ) (b:ℝ))
  refine ⟨Finset.univ.sup (fun a => (P a).totalDegree), c,
    Real.log c + Real.log (max 1 (b:ℝ)), hc, add_nonneg hc' hb', ?_⟩
  intro F _ _ _ V
  have hclear (i : Fin d) (j : σ) (m : σ →₀ ℕ) :
      IdealClears (Ideal.span {(c : 𝓞 F)}) ((V i j).coeff m) := by
    dsimp only [V]
    rw [MvPolynomial.coeff_map]
    by_cases hm : m ∈ (W i j).support
    · exact hden F (i,j) m hm
    · rw [notMem_support_iff.mp hm, map_zero]
      exact fun _ _ => ⟨0, by simp⟩
  have hbound (ψ : F →+* ℂ) (i : Fin d) (j : σ) (m : σ →₀ ℕ) :
      ‖ψ ((V i j).coeff m)‖ ≤ (b:ℝ) := by
    dsimp only [V]
    rw [MvPolynomial.coeff_map]
    by_cases hm : m ∈ (W i j).support
    · exact hb (i,j) ⟨m,hm⟩ (ψ.comp (algebraMap K F)).toRatAlgHom
    · rw [notMem_support_iff.mp hm, map_zero, map_zero, norm_zero]
      exact Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, hclear⟩
  · intro i j
    have hd : (V i j).totalDegree = (W i j).totalDegree := by
      unfold V MvPolynomial.totalDegree
      rw [support_map_of_injective _ (algebraMap K F).injective]
    rw [hd]
    exact Finset.le_sup (f := fun a => (P a).totalDegree) (Finset.mem_univ (i,j))
  · apply principal_joint_envelope _ c hc.ne' (b:ℝ)
    · rintro _ ⟨i,j,m,rfl⟩
      exact hclear i j m
    · rintro _ ⟨i,j,m,rfl⟩ ψ
      exact hbound ψ i j m
  · intro ψ i j m
    refine (hbound ψ i j m).trans ((le_max_right (1:ℝ) (b:ℝ)).trans ?_)
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp
      (le_add_of_nonneg_left hc')

end Q484.Height
