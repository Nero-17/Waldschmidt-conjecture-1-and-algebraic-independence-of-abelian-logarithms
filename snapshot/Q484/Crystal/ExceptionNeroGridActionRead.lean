import Q484.Crystal.ExceptionNeroGridAction
import Q484.Crystal.ExceptionNeroGridOrdered

namespace Q484.Crystal
open MvPolynomial
variable {I : Type} {n : ℕ} (port : Fin n → I)
    (φ : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ)

theorem exceptionNeroGridActionRead (x : (Fin n → Fin 2) → ℂ) :
    ∃ P : MvPolynomial (I × Fin 5) ℂ, P.totalDegree ≤ 5*n ∧
      ∀ z, eval z P = φ (neroGridAction port (neroGridShears z) x) := by
  classical
  refine exceptionNeroGridOrderedRead n
    (Finset.univ : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)))
    (fun v t => φ (Pi.single t.1 1) * v t.2) (fun _ => port)
    Prod.fst Prod.snd (neroGridAction port) φ ?_ x
  intro v M
  have expansion (w : (Fin n → Fin 2) → ℂ) :
      φ w = ∑ r, w r * φ (Pi.single r 1) := by
    have hu : (∑ r, w r • (Pi.single r 1 : (Fin n → Fin 2) → ℂ)) = w := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg φ hu.symm
  change φ ((neroGridMatrix port M).mulVec v) = _
  rw [expansion, Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, neroGridMatrix_apply]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem exceptionNeroGridActionRight [Finite I]
    (nodes : I × Fin 5 → Fin (5*n+1) ↪ ℂ) (h : I → NeroSL ℂ)
    (x : (Fin n → Fin 2) → ℂ)
    (hx : x ∈ LinearMap.ker (neroGridReadout n nodes (neroGridAction port) φ)) :
    neroGridAction port h x ∈ LinearMap.ker (neroGridReadout n nodes (neroGridAction port) φ) :=
  exceptionNeroGridRight n nodes (neroGridAction port) φ (exceptionNeroGridActionRead port φ)
    (exceptionNeroGridAction port) h x hx

#print axioms exceptionNeroGridActionRead
#print axioms exceptionNeroGridActionRight
end Q484.Crystal
