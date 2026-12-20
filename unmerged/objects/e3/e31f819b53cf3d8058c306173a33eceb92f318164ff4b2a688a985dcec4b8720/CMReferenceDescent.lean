import Q484.Crystal.Descent

namespace Q484.JointCrystal

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

theorem cmReferenceDescent (F : IntermediateField k K)
    (A B : ι → Matrix (Fin 2) (Fin 2) K)
    (memA : ∀ a i j, A a i j ∈ F) (memB : ∀ a i j, B a i j ∈ F)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Matrix (Fin 2) (Fin 2) K) (detX : X.det = 1)
    (intertwine : ∀ a, X * A a = B a * X) :
    ∀ i j, IsAlgebraic F (X i j) := by
  exact Q484.Crystal.quaternion_intertwiner_descent
    (F := ↥F) (K := K) (ι := ι)
    (fun a => Matrix.of fun i j => ⟨A a i j, memA a i j⟩)
    (fun a => Matrix.of fun i j => ⟨B a i j, memB a i j⟩)
    spanA X detX intertwine

#print axioms cmReferenceDescent
end Q484.JointCrystal
