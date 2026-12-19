import Q484.Crystal.ExceptionNeroFirstStart
import Q484.Crystal.ExceptionNeroFirstExchange
import Q484.Stopping.Space

namespace Q484.Crystal.NeroFirstCopy
open Classical Q484.Tensor Q484.Stopping
noncomputable section

variable {I J : Type} {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)

def firstInitialRows : Set ((Fin k → Fin d) → ℤ) :=
  {f | ∃ t, ¬ selected w first e t ∧ f = Pi.single t 1}

theorem firstInitial_iff (y : (Fin k → Fin d) → ℂ) :
    y ∈ equationSpace ℂ (firstInitialRows w first e) ↔
      ∀ t, ¬ selected w first e t → y t = 0 := by
  have hs (t : Fin k → Fin d) : integralForm ℂ (Pi.single t 1) y = y t := by
    simp [integralForm_apply, Pi.single_apply]
  rw [equationSpace_iff]
  constructor
  · intro h t ht
    exact (hs t).symm.trans (h _ ⟨t,ht,rfl⟩)
  · rintro h _ ⟨t,ht,rfl⟩
    exact (hs t).trans (h t ht)

theorem firstInitial [Fintype J] {E H L : Type} [Field E] [Fintype H] [Field L]
    [NumberField L] [Algebra L ℂ]
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (σ : E →+* ℂ)
    (u : J × (Fin k → Fin 2) → E) (V : H → J × (Fin k → Fin 2) → L)
    (β : H → ℂ) (hu : ∀ i, σ (u i) = exceptionNeroWeighted V β i)
    (hn : exceptionNeroWeighted V β ≠ 0)
    (S : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ l, (S l).det ≠ 0) (hA : ∀ l, (A₀ l).det ≠ 0) :
    let h := (tensorMatrix k (physical w first S e)).mulVec (σ ∘ firstA w first A₀ e u)
    (∃ mark, h mark ≠ 0) ∧ (∀ f ∈ firstInitialRows w first e, ∀ i, (f i).natAbs ≤ 1) ∧
      ∀ f ∈ firstInitialRows w first e, integralForm ℂ f h = 0 := by
  let B := fun l => S l * (A₀ l).map σ
  have inv (l) : (B l)⁻¹ * B l = 1 := by
    apply Matrix.nonsing_inv_mul
    rw [isUnit_iff_ne_zero]
    dsimp only [B]
    rw [Matrix.det_mul, show ((A₀ l).map σ).det = σ (A₀ l).det from (σ.map_det (A₀ l)).symm]
    exact mul_ne_zero (hS l) ((map_ne_zero σ).mpr (hA l))
  letI : Algebra E ℂ := σ.toAlgebra
  have nz : gateIota E _ u ≠ 0 := by
    intro eq
    apply hn
    funext i
    rw [← hu]
    exact congrFun eq i
  have move : (tensorMatrix k (physical w first S e)).mulVec (σ ∘ firstA w first A₀ e u) =
      firstA w first B e (gateIota E _ u) := by
    have hs : σ ∘ firstA w first A₀ e u =
        firstA w first (fun l => (A₀ l).map σ) e (gateIota E _ u) :=
      funext fun t => (firstA_coh w first A₀ e u t).symm
    rw [hs, firstA_exchange w first B e _ S (fun _ => 1) (fun l => (Matrix.mul_one (B l)).symm)]
    apply congrArg (firstA w first B e)
    funext p
    change (tensorMatrix k (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec
      (fun b => gateIota E _ u (p.1,b)) p.2 = _
    rw [tensorMatrix_one, Matrix.one_mulVec]
  dsimp only
  rw [move]
  obtain ⟨t,_,ht⟩ := firstStart_nonzero w first B e _ nz (fun l => (B l)⁻¹) inv
  refine ⟨⟨t,ht⟩,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩ i
    by_cases hi : i = a <;> simp [Pi.single_apply, hi]
  · apply (equationSpace_iff _ _ _).mp
    apply (firstInitial_iff w first e _).mpr
    exact rightInput_off w first e (fun j => (localTensor w B j).mulVec
      (fun b => gateIota E _ u (j,b)))

#print axioms firstInitial
end
end Q484.Crystal.NeroFirstCopy
