import Q484.Mixed.Period
import Q484.Mixed.ComplexTorus

namespace Q484.Mixed
open Matrix
variable {T A : Type} [AddCommGroup A]

theorem n14_no_abelian_coordinates (expA : (Fin 0 → ℂ) →+ A)
    (z : (Fin 0 ⊕ T) → ℂ) :
    complexProductExp expA z =
      (0, complexTorusExp (complexTorusFrame (fun t => z (.inr t)))) ∧
    (complexProductExp expA z = 0 ↔ ∀ t : T, ∃ a : ℤ, z (.inr t) = a) := by
  have h : (fun i : Fin 0 => z (.inl i)) = 0 := funext fun i => Fin.elim0 i
  have he : complexProductExp expA z =
      (0, complexTorusExp (complexTorusFrame (fun t => z (.inr t)))) := by
    refine Prod.ext ?_ rfl
    change expA (fun i => z (.inl i)) = 0
    rw [h, map_zero]
  refine ⟨he, ?_⟩
  rw [he, ← complexTorusExp_ker (fun t => z (.inr t))]
  exact ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩

theorem n14_no_abelian_period [Fintype T] [DecidableEq T] (Ω : Matrix (Fin 0) (Fin 0) ℂ) :
    let τ : ℂ := 2 * Real.pi * Complex.I
    period (T := T) Ω τ = τ • (1 : Matrix (Fin 0 ⊕ T) (Fin 0 ⊕ T) ℂ) ∧
    τ • period (T := T) Ω τ⁻¹ = 1 := by
  intro τ
  have eq (a : ℂ) : period (T := T) Ω a = a • (1 : Matrix (Fin 0 ⊕ T) (Fin 0 ⊕ T) ℂ) :=
    Matrix.ext (fun i j => period_empty Ω a i j)
  refine ⟨eq τ, ?_⟩
  rw [eq, smul_smul, mul_inv_cancel₀ (show τ ≠ 0 from complexTorusPeriod_ne), one_smul]
end Q484.Mixed
