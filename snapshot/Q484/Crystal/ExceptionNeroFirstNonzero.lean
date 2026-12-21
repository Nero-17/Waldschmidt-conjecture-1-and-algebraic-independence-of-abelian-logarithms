import Q484.Crystal.ExceptionNeroFirstLiftedRead
namespace Q484.Crystal.NeroFirstCopy
open Finset MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000

theorem firstNonzero {I J H L E : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field E] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (V : H → J × (Fin k → Fin 2) → L) (β : H → ℂ)
    (ind : LinearIndependent L β) (r : H) (Y : I → NeroSL L)
    (hr : gateRead w Φ B (V r) Y ≠ 0)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) E) (hA : ∀ l, (A l).det ≠ 0)
    (σ : E →+* ℂ) (he : ∀ l : I × Fin 4, algebraMap L ℂ (B l.2).det = σ (A l).det)
    (Ψ : J → (Fin k → Fin 2) → E)
    (hΨ : ∀ j a, σ (Ψ j a) = algebraMap L ℂ (Φ j a))
    (bal : ∀ j a, Ψ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (u : J × (Fin k → Fin 2) → E) (hw : ∀ i, σ (u i) = exceptionNeroWeighted V β i) :
    exceptionNeroWeighted V β ≠ 0 ∧
    firstComplexPoly w first e (receivePolynomial e (receiveShears E))
      (firstA w first A e u) Ψ ≠ 0 := by
  have nz := firstLiftedRead_nonzero w Φ B Y V β ind r hr
  refine ⟨fun h => nz (by rw [h, map_zero]), ?_⟩
  have det (l : I × Fin 4) :
      ((B l.2).map (algebraMap L ℂ) * (Y l.1).val.map (algebraMap L ℂ)).det =
        σ (A l).det := by
    rw [← Matrix.map_mul]
    refine ((algebraMap L ℂ).map_det _).symm.trans ?_
    rw [Matrix.det_mul, (Y l.1).property, mul_one, he l]
  obtain ⟨Γ,_,atPoint⟩ := firstFiniteEval w first A e σ Ψ (fun _ => 1) (fun _ => one_ne_zero)
    (fun a => (B a).map (algebraMap L ℂ)) (fun i => (Y i).val.map (algebraMap L ℂ))
    hA det bal u
  intro hz
  rw [hz, map_zero] at atPoint
  simp only [hΨ, hw] at atPoint
  exact nz atPoint.symm

#print axioms firstNonzero
end Q484.Crystal.NeroFirstCopy
