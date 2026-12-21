import Q484.Crystal.ExceptionNeroGateRational
import Q484.Crystal.ExceptionNeroWeightTable

namespace Q484.Crystal.NeroFirstCopy
open Classical Q484.Tensor
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {I J : Type} [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (B : I × Fin 4 → M₂) (e : Coord I J ≃ Fin d)

theorem firstA_exchange (B' G : I × Fin 4 → M₂)
    (g : I → M₂) (h : ∀ l, G l * B' l = B l * g l.1)
    (x : J × (Fin k → Fin 2) → ℂ) :
    (tensorMatrix k (physical w first G e)).mulVec (firstA w first B' e x) =
      firstA w first B e (firstAct w g x) := by
  have step (j : J) :
      (localTensor w G j).mulVec ((localTensor w B' j).mulVec (fun b => x (j,b))) =
      (localTensor w B j).mulVec (fun b => firstAct w g x (j,b)) := by
    change _ = (localTensor w B j).mulVec
      ((localTensor w (fun l => g l.1) j).mulVec (fun b => x (j,b)))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← localTensor_mul, ← localTensor_mul,
      show (fun l => G l * B' l) = (fun l => B l * g l.1) from funext h]
  have ha := act_rightInput w first G e
    (fun j => (localTensor w B' j).mulVec (fun b => x (j,b)))
  rw [show (fun j => (localTensor w G j).mulVec
      ((localTensor w B' j).mulVec (fun b => x (j,b)))) =
      (fun j => (localTensor w B j).mulVec (fun b => firstAct w g x (j,b))) from funext step] at ha
  exact ha

theorem firstStart_exchange {E H L : Type} [Field E] [Fintype H] [Field L]
    [NumberField L] [Algebra L ℂ]
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (σ : E →+* ℂ)
    (u : J × (Fin k → Fin 2) → E) (V : H → J × (Fin k → Fin 2) → L)
    (β : H → ℂ) (hu : ∀ i, σ (u i) = exceptionNeroWeighted V β i)
    (S : I × Fin 4 → M₂) (U : I → M₂)
    (h : ∀ l, S l * (A₀ l).map σ = B l * U l.1) :
    (tensorMatrix k (physical w first S e)).mulVec (σ ∘ firstA w first A₀ e u) =
      firstA w first B e (firstAct w U (∑ r, β r • gateIota L _ (V r))) := by
  letI : Algebra E ℂ := σ.toAlgebra
  have hg : (∑ r, β r • gateIota L _ (V r)) = gateIota E _ u := by
    funext i
    change (∑ r, β r • gateIota L _ (V r)) i = σ (u i)
    rw [hu]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exceptionNeroWeighted, mul_comm]
    rfl
  have hs : σ ∘ firstA w first A₀ e u =
      firstA w first (fun l => (A₀ l).map σ) e (gateIota E _ u) :=
    funext fun t => (firstA_coh w first A₀ e u t).symm
  rw [hs, hg]
  exact firstA_exchange w first B e _ S U h _

#print axioms firstA_exchange
#print axioms firstStart_exchange
end Q484.Crystal.NeroFirstCopy
