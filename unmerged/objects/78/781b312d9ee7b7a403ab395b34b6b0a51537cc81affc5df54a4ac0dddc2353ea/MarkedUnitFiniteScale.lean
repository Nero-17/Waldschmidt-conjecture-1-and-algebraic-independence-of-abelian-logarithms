import Q484.HeightFull.MarkedUnitCost
import Q484.HeightFull.MarkedUnit
import Q484.AddChange.Eval

namespace Q484.Height.MarkedUnit
open NumberField Q484.Local Q484.AddChange MvPolynomial Real

theorem finite_scale {K J : Type} [Field K] [NumberField K] [Finite J] (u : J → Kˣ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ (f : FinitePlace F → ℝ) (g : InfinitePlace F → ℝ),
        (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ H) ∧
        (∀ (v : FinitePlace F) j, |modulus v.val
          (Units.map (algebraMap K F).toMonoidHom (u j))| ≤ f v) ∧
        (∀ (v : InfinitePlace F) j, |modulus (NumberField.place v.embedding)
          (Units.map (algebraMap K F).toMonoidHom (u j))| ≤ g v) := by
  let P : J ⊕ J → MvPolynomial Unit K :=
    Sum.elim (fun j => C (u j : K)) (fun j => C (↑(u j)⁻¹ : K))
  obtain ⟨n,c,b,hc,hb,h0,arch,fin⟩ := eval_bounds P
  obtain ⟨H,hH,hcost⟩ := Q484.HeightFull.markedUnitCost (fun v => log (b v)) (log c)
    (fun v => log_nonneg (hb v)) (h0.mono (fun v h => by simp [h]))
  refine ⟨H,hH,?_⟩
  intro F _ _ _
  obtain ⟨w,r,hr,hw,hs⟩ := hcost F
  refine ⟨_,_,fun v => mul_nonneg (log_nonneg (hb (w v))) (hr v).le,
    fun _ => log_nonneg hc,hs,?_,?_⟩
  · intro v j
    obtain ⟨L,hL,hU,hA,σ,hσ⟩ := finiteRealization K v
    have hres (z : K) : ‖algebraMap K L z‖ = (w v z)^r v := by
      rw [← σ.commutes z,hσ,hw]
    have he (i : J ⊕ J) := fin (w v) (r v) (hr v) L hres i (fun _ => 0) 1 le_rfl (by simp)
    apply modulus_abs
    · change v (algebraMap K F (u j : K)) ≤ _
      rw [← hσ, σ.commutes, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (hb _))]
      simpa [P] using he (.inl j)
    · rw [← map_inv]
      change v (algebraMap K F (↑(u j)⁻¹ : K)) ≤ _
      rw [← hσ, σ.commutes, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (hb _))]
      simpa [P] using he (.inr j)
  · intro v j
    letI := (v.embedding.comp (algebraMap K F)).toAlgebra
    have he (i : J ⊕ J) := arch i (fun _ => 0) 1 le_rfl (by simp)
    apply modulus_abs
    · change ‖algebraMap K ℂ (u j : K)‖ ≤ _
      rw [Real.exp_log (zero_lt_one.trans_le hc)]
      simpa [P] using he (.inl j)
    · rw [← map_inv]
      change ‖algebraMap K ℂ (↑(u j)⁻¹ : K)‖ ≤ _
      rw [Real.exp_log (zero_lt_one.trans_le hc)]
      simpa [P] using he (.inr j)

#print axioms finite_scale
end Q484.Height.MarkedUnit
