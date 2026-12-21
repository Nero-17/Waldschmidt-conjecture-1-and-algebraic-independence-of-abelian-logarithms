import Q484.Crystal.ExceptionNeroGridAction
import Q484.Crystal.ExceptionNeroJointImage

namespace Q484.Crystal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
noncomputable section
variable {I A Ω : Type} {N : ℕ} [Fintype A]
    (port : A → Fin N → I)
    (φ : A → ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)

def neroOrderedRead :
    (A → (Fin N → Fin 2) → ℂ) →ₗ[ℂ] ((I → NeroSL ℂ) → ℂ) where
  toFun x g := ∑ a, φ a (neroGridAction (port a) g (x a))
  map_add' x y := by funext g; simp [Finset.sum_add_distrib]
  map_smul' t x := by funext g; simp [Finset.mul_sum]

theorem exceptionNeroOrderedProduct (p : Fin N → I) (g : I → NeroSL ℂ)
    (v : Fin N → Fin 2 → ℂ) :
    neroGridAction p g (fun s => ∏ j, v j (s j)) =
      fun r => ∏ j, (g (p j)).val.mulVec (v j) (r j) := by
  funext r
  change (neroGridMatrix p g).mulVec (fun s => ∏ j, v j (s j)) r = _
  simp only [Matrix.mulVec, dotProduct, neroGridMatrix_apply]
  rw [Fintype.prod_sum (fun j (b : Fin 2) => (g (p j)).val (r j) b * v j b)]
  simp only [Finset.prod_mul_distrib]

theorem exceptionNeroOrderedPure (a : A) (v : Fin N → Fin 2 → ℂ) :
    (fun g : I → NeroSL ℂ => φ a (fun r => ∏ j, (g (port a j)).val.mulVec (v j) (r j)))
      ∈ LinearMap.range (neroOrderedRead port φ) := by
  classical
  let x : (Fin N → Fin 2) → ℂ := fun s => ∏ j, v j (s j)
  refine ⟨fun b => if b = a then x else 0, ?_⟩
  funext g
  change (∑ b, φ b (neroGridAction (port b) g (if b = a then x else 0))) = _
  rw [Finset.sum_eq_single a, if_pos rfl]
  · exact congrArg (φ a) (exceptionNeroOrderedProduct (port a) g v)
  · intro b _ h
    rw [if_neg h, map_zero, map_zero]
  · simp

variable [Fintype I] [DecidableEq I] [Fintype Ω]

open Classical in
theorem exceptionNeroOrderedJoint (w : ℂ) (hw : w^2 = -3) :
    ∃ R U : Fin 4 → Fin 5 → ℂ,
    ∀ (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
      (n d M : I → ℕ) (t k : Ω → I → ℕ)
      (_ : ∀ i, 4 ∣ n i) (_ : ∀ i, 4*d i ≤ n i)
      (_ : ∀ ω i, t ω i ≤ d i) (_ : ∀ i, M i = n i-d i)
      (_ : ∀ ω i, Even (t ω i)) (_ : ∀ ω i, k ω i ≤ t ω i),
    neroJointRows ℓ c n M t k w R U ⊆ LinearMap.range (neroOrderedRead port φ) ↔
      ∀ G ∈ neroEvenProducts ℂ M, ∃ x : A → (Fin N → Fin 2) → ℂ, ∀ g : I → NeroSL ℂ,
        (∑ a, φ a (neroGridAction (port a) g (x a))) =
          neroPolarFunction t k ℓ c g * G g := by
  obtain ⟨R,U,H⟩ := exceptionNeroJointImage (I:=I) (Ω:=Ω) w hw
  refine ⟨R,U,?_⟩
  intro ℓ c n d M t k hn hb ht hM et hk
  have stable : ∀ h F, F ∈ LinearMap.range (neroOrderedRead port φ) →
      neroRightTranslate h F ∈ LinearMap.range (neroOrderedRead port φ) := by
    rintro h _ ⟨x,rfl⟩
    refine ⟨fun a => neroGridAction (port a) h (x a), ?_⟩
    funext g
    exact Finset.sum_congr rfl fun a _ => congrArg (φ a)
      (exceptionNeroGridAction (port a) g h (x a))
  rw [H _ ℓ c n d M t k hn hb ht hM et hk stable]
  constructor
  · intro h G hG
    obtain ⟨x,hx⟩ := h G hG
    exact ⟨x,fun g => congrFun hx g⟩
  · intro h G hG
    obtain ⟨x,hx⟩ := h G hG
    exact ⟨x,funext hx⟩

#print axioms exceptionNeroOrderedPure
#print axioms exceptionNeroOrderedJoint
end
end Q484.Crystal
