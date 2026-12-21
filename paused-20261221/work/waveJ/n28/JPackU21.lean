import JActualU21

namespace Q484.Curve
variable {B C W : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup W] [Module ℚ W]

theorem actualEvaluationGraph (π : C →ₗ[ℚ] B) (r : C →ₗ[ℚ] W)
    (hs : Function.Surjective π) (hk : LinearMap.ker π ≤ LinearMap.ker r) :
    (∀ w, ((0 : B), w) ∈ LinearMap.range (π.prod r) → w = 0) ∧
    ∃ f : B →ₗ[ℚ] W, ∀ b w, (b, w) ∈ LinearMap.range (π.prod r) ↔ w = f b := by
  let E := LinearMap.quotKerEquivOfSurjective π hs
  let R := (LinearMap.ker π).liftQ r hk
  have hrange : LinearMap.range (π.prod r) = LinearMap.range (E.toLinearMap.prod R) := by
    apply le_antisymm
    · rintro _ ⟨c,rfl⟩
      exact ⟨(LinearMap.ker π).mkQ c,rfl⟩
    · rintro _ ⟨q,rfl⟩
      obtain ⟨c,rfl⟩ := (LinearMap.ker π).mkQ_surjective q
      exact ⟨c,rfl⟩
  rw [hrange]
  exact actualQuotientGraph E.toLinearMap R E.surjective (LinearMap.ker_eq_bot.mpr E.injective)

theorem actualEvaluationFactor (π : C →ₗ[ℚ] B) (r : C →ₗ[ℚ] W)
    (hs : Function.Surjective π) (hk : LinearMap.ker π ≤ LinearMap.ker r) :
    ∃! f : B →ₗ[ℚ] W, f.comp π = r := by
  obtain ⟨_,f,hf⟩ := actualEvaluationGraph π r hs hk
  have hfac : f.comp π = r := by
    ext c
    exact ((hf (π c) (r c)).mp ⟨c,rfl⟩).symm
  refine ⟨f,hfac,?_⟩
  intro g hg
  ext b
  obtain ⟨c,rfl⟩ := hs b
  exact DFunLike.congr_fun (hg.trans hfac.symm) c

end Q484.Curve
