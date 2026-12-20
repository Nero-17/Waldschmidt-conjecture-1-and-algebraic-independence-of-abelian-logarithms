import Q484.HeightFull.RankFinePrimaryZero
import Q484.HeightFull.RankFinePrimaryRep

namespace Q484.Height
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T] [Finite T]

theorem rankFinePrimary :
    ∃ j : (ℤ_[p] ⊗[ℤ] T) →+ T, Function.Injective j ∧
      (∀ z, ∃ b : ℕ, p^b • j z = 0) ∧ (∀ z, (1 : ℤ_[p]) ⊗ₜ[ℤ] j z = z) ∧
      (∀ t, (∃ b : ℕ, p^b • t = 0) → j (1 ⊗ₜ[ℤ] t) = t) :=
  rankFinePrimaryLift p T (rankFinePrimaryRep p T)

theorem rankFinePrimaryFinite : Finite (ℤ_[p] ⊗[ℤ] T) := by
  obtain ⟨j,hj,_⟩ := rankFinePrimary p T
  exact Finite.of_injective j hj

theorem rankFinePrimaryEquiv :
    ∃ (H : AddSubgroup T) (e : (ℤ_[p] ⊗[ℤ] T) ≃+ H),
      (∀ t, t ∈ H ↔ ∃ b : ℕ, p^b • t = 0) ∧
      ∀ t : H, e.symm t = (1 : ℤ_[p]) ⊗ₜ[ℤ] t.val := by
  obtain ⟨j,hj,hp,he,ht⟩ := rankFinePrimary p T
  let e : (ℤ_[p] ⊗[ℤ] T) ≃+ j.range :=
    AddEquiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h => hj (congrArg Subtype.val h), fun t => by
        obtain ⟨z,hz⟩ := t.property
        exact ⟨z, Subtype.ext hz⟩⟩
  refine ⟨j.range,e,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨z,rfl⟩
      exact hp z
    · intro h
      exact ⟨_, ht t h⟩
  · intro t
    obtain ⟨z,rfl⟩ := e.surjective t
    rw [e.symm_apply_apply]
    exact (he z).symm

#print axioms rankFinePrimary
#print axioms rankFinePrimaryEquiv
end Q484.Height
