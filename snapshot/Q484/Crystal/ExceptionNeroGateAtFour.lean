import Q484.Crystal.ExceptionNeroJointImage
import Q484.Crystal.ExceptionNeroGateSpan

namespace Q484.Crystal
open scoped Classical
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω]

theorem exceptionNeroGateAtFour (w : K) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∃ R U : Fin 4 → Fin 5 → K,
      neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
        neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) := by
  obtain ⟨R,U,H⟩ := exceptionNeroJointImage (I := I) (Ω := Ω) w hw
  let M := fun i => 3*d i
  let F := neroPolarFunction t k ℓ c
  exact ⟨R,U,(H (neroGateSpan M F) ℓ c (fun i => 4*d i) d M t k
    (fun i => dvd_mul_right 4 (d i)) (fun _ => le_rfl) ht (fun i => by unfold M; omega)
    et hk (exceptionNeroGateStable M F)).mpr (exceptionNeroGateStart M F)⟩

theorem exceptionNeroGateFinite (w : K)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (rows : ∃ R U : Fin 4 → Fin 5 → K,
      neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
        neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c)) :
    ∃ R U : Fin 4 → Fin 5 → K,
      ∀ Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U,
        ∃ (n : ℕ) (b : Fin n → K) (A : Fin n → I → NeroSL K)
          (G : Fin n → (I → NeroSL K) → K),
          (∀ j, G j ∈ neroEvenProducts K (fun i => 3*d i)) ∧
          (∑ j, b j • neroRightTranslate (A j) (neroPolarFunction t k ℓ c * G j)) = Z := by
  obtain ⟨R,U,H⟩ := rows
  refine ⟨R,U,?_⟩
  intro Z hZ
  obtain ⟨n,b,Y,hy⟩ := Submodule.mem_span_set'.mp (H hZ)
  choose A G hG eq using fun j => (Y j).property
  refine ⟨n,b,A,G,hG,?_⟩
  exact (Finset.sum_congr rfl fun j _ => congrArg (fun x => b j • x) (eq j).symm).trans hy

#print axioms exceptionNeroGateAtFour
#print axioms exceptionNeroGateFinite
end Q484.Crystal
