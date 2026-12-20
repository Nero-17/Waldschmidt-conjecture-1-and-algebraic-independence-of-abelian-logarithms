import Q484.MixedSlots.ThreeGridReceiveBothN6
import Q484.Crystal.Unipotent

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J] (K : Type) [Field K] {d : ℕ}
    (e : Coord I J ≃ Fin d)

def receiveShears (l : Label I J) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Label I J × Fin 5) K) :=
  let x := fun i : Fin 5 => (X (l,i) : MvPolynomial (Label I J × Fin 5) K)
  !![1,x 0;0,1] * !![1,0;x 1,1] * !![1,x 2;0,1] * !![1,0;x 3,1] * !![1,x 4;0,1]

theorem receiveShears_det (l : Label I J) : (receiveShears K l).det = 1 := by
  simp only [receiveShears, Matrix.det_mul]
  simp [Matrix.det_fin_two]

theorem receiveShears_map {L : Type} [Field L] (τ : K →+* L) (Γ : Label I J × Fin 5 → L) :
    ((receivePolynomial e (receiveShears K)).map (eval₂Hom τ Γ)) =
      receiveMatrix e 1 (fun l => fiveShears (fun i => Γ (l,i))) := by
  rw [receivePolynomial_map]
  congr 1
  funext l
  simp only [receiveShears, fiveShears, upperShear, lowerShear, Matrix.map_mul]
  congr 1 <;> simp [Matrix.map_apply, Matrix.of_apply, Matrix.map_of]

theorem receiveShears_both {L : Type} [Field L] [Algebra K ℂ] (τ : K →+* L)
    (Γ : Label I J × Fin 5 → L) :
    ((receivePolynomial e (receiveShears K)).map (eval₂Hom τ Γ)).det = 1 ∧
    ∀ z : Label I J × Fin 5 → ℂ,
      ((receivePolynomial e (receiveShears K)).map (eval₂Hom (algebraMap K ℂ) z)).det = 1 :=
  receivePolynomial_both e _ τ Γ (receiveShears_det K)

#print axioms receiveShears_both
#print axioms receiveShears_map
end
end Q484.Crystal.NeroFirstCopy
