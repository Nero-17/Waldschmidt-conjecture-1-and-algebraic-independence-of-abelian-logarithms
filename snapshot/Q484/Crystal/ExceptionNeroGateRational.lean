import Q484.Crystal.ExceptionNeroFirstArrow

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical

def gateIota (L X : Type) [Field L] [Algebra L ℂ] : (X → L) →ₗ[L] (X → ℂ) where
  toFun x p := algebraMap L ℂ (x p)
  map_add' x y := by funext p; exact map_add (algebraMap L ℂ) _ _
  map_smul' a x := by
    funext p
    change algebraMap L ℂ (a * x p) = a • algebraMap L ℂ (x p)
    rw [map_mul, Algebra.smul_def]

theorem firstA_coh {I J L : Type} [Field L] [Algebra L ℂ] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) L) (e : Coord I J ≃ Fin d) :
    ∀ x i, firstA w first (fun l => (B l).map (algebraMap L ℂ)) e (gateIota L _ x) i =
      algebraMap L ℂ (firstA w first B e x i) := by
  intro x i
  simp [firstA, rightInput, LinearMap.sum_apply, Finset.sum_apply, insertWord,
    Matrix.mulVec, dotProduct, localTensor, gateIota, apply_ite (algebraMap L ℂ)]

end
end Q484.Crystal.NeroFirstCopy
