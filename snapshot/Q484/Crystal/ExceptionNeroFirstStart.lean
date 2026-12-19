import Q484.Crystal.ExceptionNeroFirstSupport
import Q484.Crystal.ExceptionNeroGateRational
import Q484.Crystal.ExceptionNeroWeightTable

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Classical Q484.Tensor

variable {I J E : Type} [Field E] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (e : Coord I J ≃ Fin d)

def firstSeed (u : J × (Fin k → Fin 2) → E) (t : Fin k → Fin d) : E :=
  rightInput w first (fun j b => u (j,b)) (e.symm ∘ t)

theorem firstStart_nonzero (u : J × (Fin k → Fin 2) → E) (hu : u ≠ 0)
    (C : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (hC : ∀ l, C l * A₀ l = 1) :
    ∃ t, selected w first e t ∧ firstA w first A₀ e u t ≠ 0 := by
  by_contra! hz
  apply hu
  funext ⟨j,b⟩
  have hj : (localTensor w A₀ j).mulVec (fun c => u (j,c)) = 0 := by
    funext c
    have ha : e.symm ∘ (e ∘ address w first j c) = address w first j c :=
      funext fun s => e.symm_apply_apply _
    have h := hz (e ∘ address w first j c) ⟨j,c,ha⟩
    let x := fun i => (localTensor w A₀ i).mulVec (fun a => u (i,a))
    change rightInput w first x (e.symm ∘ (e ∘ address w first j c)) = 0 at h
    rw [ha] at h
    exact (congrFun (read_rightInput w first j x) c).symm.trans h
  have he := congrArg (localTensor w C j).mulVec hj
  rw [Matrix.mulVec_mulVec, ← localTensor_mul, show (fun l => C l * A₀ l) =
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) E)) from funext hC, Matrix.mulVec_zero] at he
  change (tensorMatrix k (1 : Matrix (Fin 2) (Fin 2) E)).mulVec (fun c => u (j,c)) = 0 at he
  rw [tensorMatrix_one, Matrix.one_mulVec] at he
  exact congrFun he b

theorem firstStart {H L : Type} [Fintype H] [Field L] [NumberField L] [Algebra L ℂ]
    (V : H → J × (Fin k → Fin 2) → L) (β : H → ℂ)
    (ι : (J × (Fin k → Fin 2) → L) →ₗ[L] (J × (Fin k → Fin 2) → ℂ))
    (hi : ∀ x i, ι x i = algebraMap L ℂ (x i)) (σ : E →+* ℂ)
    (u : J × (Fin k → Fin 2) → E) (hu : ∀ i, σ (u i) = exceptionNeroWeighted V β i)
    (hn : exceptionNeroWeighted V β ≠ 0)
    (C : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (hC : ∀ l, C l * A₀ l = 1) :
    (∀ t, σ (firstA w first A₀ e u t) =
      firstA w first (fun l => (A₀ l).map σ) e (∑ r, β r • ι (V r)) t) ∧
    (∀ t, ¬selected w first e t → firstA w first A₀ e u t = 0) ∧
    ∃ t, selected w first e t ∧ firstA w first A₀ e u t ≠ 0 := by
  refine ⟨?_, rightInput_off w first e
    (fun j => (localTensor w A₀ j).mulVec (fun b => u (j,b))), ?_⟩
  · letI : Algebra E ℂ := σ.toAlgebra
    have hg : (∑ r, β r • ι (V r)) = gateIota E _ u := by
      funext i
      change (∑ r, β r • ι (V r)) i = σ (u i)
      rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hi, exceptionNeroWeighted,
        mul_comm]
    intro t
    rw [hg]
    exact (firstA_coh w first A₀ e u t).symm
  · refine firstStart_nonzero w first A₀ e u ?_ C hC
    intro hz
    apply hn
    funext i
    simp only [← hu, hz, Pi.zero_apply, map_zero]

#print axioms firstStart_nonzero
#print axioms firstStart
end
end Q484.Crystal.NeroFirstCopy
