import Q484.HeightFull.ChosenSignedFixedFieldMass
import Q484.HeightFull.ChosenModelIdeal
import Q484.Local.LiftEnvelope

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Local Q484.HeightGrid MvPolynomial NumberField
open scoped Classical
variable {I J F : Type} [Field F] [NumberField F] [DecidableEq (Col I J)] {n : ℕ}
    (re : Fin n ≃ Col I J) (c : Fin 2 → F)

theorem finalJetFixedField_clear {d : ℕ}
    (hc : ∀ j, ∃ z : 𝓞 F, (d:F)*c j = algebraMap (𝓞 F) F z)
    (t : Fin n) (x : Fin 2 × Fin 3) : clearsGrid d (finalJetFixedField re c t x) := by
  obtain ⟨j,b⟩ := x
  obtain ⟨z,hz⟩ := hc j
  have lift (i : Fin 2) : ∃ w : 𝓞 F, algebraMap (𝓞 F) F w = finalJetFixedAxis F re j t i := by
    by_cases h : Col.fixed i j = re t
    · exact ⟨1, by simp [finalJetFixedAxis,Pi.single_apply,h]⟩
    · exact ⟨0, by simp [finalJetFixedAxis,Pi.single_apply,h]⟩
  obtain ⟨u,hu⟩ := lift 0
  obtain ⟨v,hv⟩ := lift 1
  unfold finalJetFixedField
  dsimp only
  split
  · exact ⟨C (d:𝓞 F) * (X (j,1) * C u), by simp only [map_mul,map_C,map_X,map_natCast,hu]⟩
  split
  · refine ⟨(C (d:𝓞 F) * (C (6:𝓞 F) * X (j,0)^2) - C z) * C u, ?_⟩
    simp only [map_mul,map_sub,map_C,map_X,map_pow,map_ofNat,map_natCast,hu,← hz]
    ring
  · exact ⟨C (d:𝓞 F) * (X (j,0) * C u + C v), by
      simp only [map_mul,map_add,map_C,map_X,map_natCast,hu,hv]⟩

theorem finalJetFixedField_envelope {d : ℕ} (hd : d ≠ 0)
    (hc : ∀ j, ∃ z : 𝓞 F, (d:F)*c j = algebraMap (𝓞 F) F z)
    {B : ℝ} (hB : ∀ σ : F →ₐ[ℚ] ℂ, ∀ j, ‖σ (c j)‖ ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ t x m, (finalJetFixedField re c t x).coeff m = z)
      (Real.log d + Real.log (max 1 (7+B))) := by
  refine principal_joint_envelope _ d hd (7+B) ?_ ?_
  · rintro _ ⟨t,x,m,rfl⟩
    exact Q484.CompareFull.chosenGridPrincipal (finalJetFixedField_clear re c hc t x) m
  · rintro _ ⟨t,x,m,rfl⟩ σ
    refine le_trans ?_ (finalJetFixedField_mass σ.toRatAlgHom re c (hB _) t x)
    let P := finalJetFixedField re c t x
    change ‖σ.toRatAlgHom (P.coeff m)‖ ≤ nodeMass σ.toRatAlgHom 1 P
    simp only [nodeMass,Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
    by_cases hm : m ∈ P.support
    · exact Finset.single_le_sum (fun i _ => norm_nonneg _) hm
    · rw [notMem_support_iff.mp hm,map_zero,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _

#print axioms finalJetFixedField_envelope
end Q484.Signed.Direct
