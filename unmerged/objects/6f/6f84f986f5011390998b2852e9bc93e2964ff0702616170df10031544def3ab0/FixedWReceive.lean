import Q484.HeightComplex.EnvelopeFixed
import Q484.AddChange.LetterSum
import Q484.Division.IntegralNorm

namespace Q484.Height
open NumberField Q484.Local Q484.Division
open scoped Classical

theorem fixedW_receive {σ L : Type} [Fintype σ] [Field L] [NumberField L] {d : ℕ}
    (q : ℕ) [Fact q.Prime] (W₀ : Fin d → σ → MvPolynomial σ L) :
    ∃ (e : ℕ) (G : ℝ), 0 ≤ G ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra L F],
      let W := fun i j => MvPolynomial.map (algebraMap L F) (W₀ i j)
      (∀ i j, (W i j).totalDegree ≤ e) ∧
      jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G ∧
      (∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      ∀ {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[q] Cp]
        {V : Type} (ι : V → (F →+* Cp)), ∀ v i j m, ‖ι v ((W i j).coeff m)‖ ≤ Real.exp G := by
  obtain ⟨e,c,H,hc,hH,h⟩ := fixedW_envelope W₀
  have hp : 0 < ‖(c : ℚ_[q])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hc.ne')
  refine ⟨e, max H (Real.log (‖(c : ℚ_[q])‖⁻¹)), hH.trans (le_max_left _ _), ?_⟩
  intro F _ _ _ W
  obtain ⟨he,hw,hwA,clear⟩ := h F
  refine ⟨he,hw.mono (fun _ hx => hx) (le_max_left _ _),
    fun ψ i j m => (hwA ψ i j m).trans (Real.exp_le_exp.mpr (le_max_left _ _)), ?_⟩
  intro Cp _ _ _ V ι v i j m
  obtain ⟨b,hb⟩ := clear i j m (c : 𝓞 F) (Ideal.subset_span (Set.mem_singleton _))
  have hi := integral_norm_le_one (ι v) b
  have hn : ‖(c : Cp)‖ = ‖(c : ℚ_[q])‖ := by
    simpa only [map_natCast] using norm_algebraMap' Cp (c : ℚ_[q])
  rw [← hb, map_mul, map_natCast, map_natCast, norm_mul, hn] at hi
  refine le_trans ?_ ((Real.log_le_iff_le_exp (inv_pos.mpr hp)).mp (le_max_right _ _))
  rw [← one_div, le_div_iff₀ hp, mul_comm]
  exact hi

#print axioms fixedW_receive
end Q484.Height
