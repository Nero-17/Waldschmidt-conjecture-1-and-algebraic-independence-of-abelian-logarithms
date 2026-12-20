import Mathlib

namespace Q484.NeroReview

theorem separateRoots :
    (∀ σ : ℂ ≃+* ℂ, ∃ z : ℂ, z ^ 2 = -1 ∧ σ z = Complex.I) ∧
    ¬ ∃ z : ℂ, z ^ 2 = -1 ∧ ∀ σ : ℂ ≃+* ℂ, σ z = Complex.I := by
  constructor
  · intro σ
    refine ⟨σ.symm Complex.I, ?_, σ.apply_symm_apply _⟩
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  · rintro ⟨z, _, h⟩
    have hz : z = Complex.I := h (RingEquiv.refl ℂ)
    subst z
    have hc : -Complex.I = Complex.I :=
      Complex.conj_I.symm.trans (h (starRingAut : ℂ ≃+* ℂ))
    have him := congrArg Complex.im hc
    norm_num at him

theorem oneBadIndex (α : Type) [Nontrivial α] :
    (∀ i : α, ∃ r : α, r ≠ i) ∧
    (∀ r : α, ∃! i : α, ¬ (r ≠ i)) ∧
    ¬ ∃ r : α, ∀ i : α, r ≠ i := by
  refine ⟨fun i => exists_ne i, ?_, ?_⟩
  · intro r
    exact ⟨r, fun h => h rfl, fun i hi => (not_not.mp hi).symm⟩
  · rintro ⟨r,h⟩
    exact h r rfl

theorem separateSurjections :
    ∃ P : ℚ →ₗ[ℚ] (ℚ × ℚ),
      Function.Surjective (fun x => (P x).1) ∧
      Function.Surjective (fun x => (P x).2) ∧ ¬ Function.Surjective P := by
  refine ⟨(LinearMap.id : ℚ →ₗ[ℚ] ℚ).prod LinearMap.id,
    fun x => ⟨x,rfl⟩, fun y => ⟨y,rfl⟩, ?_⟩
  intro h
  obtain ⟨x,hx⟩ := h (0,1)
  have h0 : x = 0 := congrArg Prod.fst hx
  have h1 : x = 1 := congrArg Prod.snd hx
  exact zero_ne_one (h0.symm.trans h1)

#print axioms separateRoots
#print axioms oneBadIndex
#print axioms separateSurjections
end Q484.NeroReview
