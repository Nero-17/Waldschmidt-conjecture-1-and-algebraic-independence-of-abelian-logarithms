import Q484.Tensor.Relabel
import Q484.MixedSlots.ThreeGridDDetN6
import Q484.Crystal.ExceptionNeroFirstSupport
namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor
open scoped Classical
variable {I J K : Type} [Field K] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (e : Coord I J ≃ Fin d) (S : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)

theorem firstPhysicalDet (hs : ∀ l, (S l).det ≠ 0) : (physical w first S e).det ≠ 0 := by
  have hh : physical w first S e = receiveMatrix e 1 (fun l => S (original w first l)) := by
    ext a b
    simp only [physical, receiveMatrix, Matrix.of_apply]
    rcases e.symm a with x | ⟨l,i⟩ <;> rcases e.symm b with y | ⟨m,j⟩ <;> rfl
  rw [hh]
  exact receiveMatrix_det_ne_zero e 1 _ one_ne_zero (fun l => hs _)

theorem firstPhysicalScalar [Fintype J] (c : ℂ)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) K) (σ : K →+* ℂ)
    (u : J × (Fin k → Fin 2) → K) :
    (tensorMatrix k (receiveMatrix e c (fun l => S (original w first l)))).mulVec
        (σ ∘ firstA w first B e u) =
      (tensorMatrix k (physical w first S e)).mulVec (σ ∘ firstA w first B e u) := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : selected w first e t
  · obtain ⟨j,b,h⟩ := ht
    apply congrArg (· * (σ ∘ firstA w first B e u) t)
    simp only [tensorMatrix, Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro i _
    have he : e.symm (t i) = Sum.inr (copy w first j i,b i) := congrFun h i
    simp only [receiveMatrix, physical, Matrix.of_apply, he]
    rcases e.symm (a i) with x | ⟨m,r⟩ <;> rfl
  · have hz : firstA w first B e u t = 0 :=
      rightInput_off w first e (fun j => (localTensor w B j).mulVec (fun b => u (j,b))) t ht
    simp only [Function.comp_apply, hz, map_zero, mul_zero]

#print axioms firstPhysicalDet
#print axioms firstPhysicalScalar
end Q484.Crystal.NeroFirstCopy

