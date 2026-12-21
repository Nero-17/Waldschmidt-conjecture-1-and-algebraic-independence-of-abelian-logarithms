import Q484.Crystal.ExceptionNeroGateReverse

namespace Q484.Crystal
open scoped Classical
variable {K I Ω D : Type} [Field K] [Fintype I]

theorem exceptionNeroGateUnit (M : I → ℕ) : 1 ∈ neroEvenProducts K M := by
  apply Submodule.subset_span
  refine ⟨fun _ => 0, fun _ => 1, fun i => ⟨Nat.zero_le _, Even.zero, ?_⟩, ?_⟩
  · apply Submodule.subset_span
    simp [exceptionFourWords]
  · funext g
    simp

variable [CharZero K] [DecidableEq I] [Fintype Ω] [AddCommMonoid D] [Module K D]

theorem exceptionNeroGateLift (w : K) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∃ R U : Fin 4 → Fin 5 → K,
      ∀ (T : D →ₗ[K] ((I → NeroSL K) → K)),
      neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆ LinearMap.range T →
      (∀ A f, f ∈ LinearMap.range T → neroRightTranslate A f ∈ LinearMap.range T) →
      (∀ G ∈ neroEvenProducts K (fun i => 3*d i), ∃ x, T x = neroPolarFunction t k ℓ c * G) ∧
      (∃ x, T x = neroPolarFunction t k ℓ c) := by
  obtain ⟨R,U,_,expand⟩ := exceptionNeroGateReverse w hw ℓ c d t k ht et hk
  refine ⟨R,U,?_⟩
  intro T rows stable
  have lift : ∀ G ∈ neroEvenProducts K (fun i => 3*d i),
      ∃ x, T x = neroPolarFunction t k ℓ c * G := by
    intro G hG
    obtain ⟨n,b,A,Z,hZ,eq⟩ := expand G hG
    change neroPolarFunction t k ℓ c * G ∈ LinearMap.range T
    rw [← eq]
    exact (LinearMap.range T).sum_mem fun j _ =>
      (LinearMap.range T).smul_mem (b j) (stable (A j) (Z j) (rows (hZ j)))
  refine ⟨lift,?_⟩
  simpa only [mul_one] using lift 1 (exceptionNeroGateUnit _)

#print axioms exceptionNeroGateLift
end Q484.Crystal
