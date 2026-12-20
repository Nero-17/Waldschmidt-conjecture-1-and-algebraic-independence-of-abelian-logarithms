import Q484.Crystal.ExceptionNeroOrderedJoint
import Q484.Crystal.ExceptionNeroGridConj
import Q484.Crystal.ExceptionNeroMultiplierMerge

namespace Q484.Crystal
variable {I A : Type} [Fintype A] {N : ℕ}

theorem exceptionNeroImageRational (W : Submodule ℂ (A → (Fin N → Fin 2) → ℂ))
    (F : Set (A → (Fin N → Fin 2) → ℚ))
    (rows : ∀ x, x ∈ W ↔ ∀ f ∈ F, ∑ a, ∑ j, (f a j : ℂ) * x a j = 0)
    (x : A → (Fin N → Fin 2) → ℂ) (hx : x ∈ W) :
    (fun a j => star (x a j)) ∈ W := by
  apply (rows _).mpr
  intro f hf
  simpa using congrArg (starRingEnd ℂ) ((rows x).mp hx f hf)

theorem exceptionNeroImageStable (port : A → Fin N → I)
    (φ : A → ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (W : Submodule ℂ (A → (Fin N → Fin 2) → ℂ))
    (fixed : ∀ a r, star (φ a (neroGridAction (port a) (fun _ => neroGridJ)
      (Pi.single r 1))) = φ a (Pi.single r 1))
    (act : ∀ h x, x ∈ W → (fun a => neroGridAction (port a) h (x a)) ∈ W)
    (rational : ∀ x, x ∈ W → (fun a j => star (x a j)) ∈ W) :
    ∀ f ∈ W.map (neroOrderedRead port φ),
      (∀ h, neroRightTranslate h f ∈ W.map (neroOrderedRead port φ)) ∧
      (fun g => star (f (neroGridMul (fun _ => neroGridJ) (neroGridConj g)))) ∈
        W.map (neroOrderedRead port φ) := by
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · intro h
    refine ⟨_,act h x hx,?_⟩
    funext g
    change (∑ a, φ a (neroGridAction (port a) g (neroGridAction (port a) h (x a)))) =
      ∑ a, φ a (neroGridAction (port a) (neroGridMul g h) (x a))
    simp only [exceptionNeroGridAction]
  · refine ⟨_,rational x hx,?_⟩
    funext g
    change (∑ a, φ a (neroGridAction (port a) g (fun j => star (x a j)))) =
      (starRingEnd ℂ) (∑ a, φ a (neroGridAction (port a)
        (neroGridMul (fun _ => neroGridJ) (neroGridConj g)) (x a)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = star (φ a (neroGridAction (port a)
      (neroGridMul (fun _ => neroGridJ) (neroGridConj g)) (x a)))
    rw [← exceptionNeroGridAction,
      exceptionNeroGridFixed (port a) (φ a) _ (fixed a), exceptionNeroGridConj]

#print axioms exceptionNeroImageRational
#print axioms exceptionNeroImageStable
end Q484.Crystal
