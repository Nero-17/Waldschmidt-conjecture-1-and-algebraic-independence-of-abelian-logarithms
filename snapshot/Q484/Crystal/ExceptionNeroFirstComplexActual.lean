import Q484.Crystal.ExceptionNeroFirstComplexDescent
import Q484.Crystal.ExceptionNeroFirstComplexNorm

namespace Q484.Crystal.NeroFirstCopy
open Finset

theorem firstComplexActual {I J L : Type} [Fintype I] [DecidableEq I]
    [Field L] [CharZero L] {k : ℕ}
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hn : w₀ ≠ 0)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (a b : L) (hp : (!![a,bar a;b,bar b] : Matrix (Fin 2) (Fin 2) L).det ≠ 0)
    (word : J → Fin k → I × Fin 4) (first : Fin k)
    (Φ : J → (Fin k → Fin 2) → L)
    (bal : ∀ j u, doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i)) j u ≠ 0 → ∀ i,
      ((univ.filter fun t => (doubleWord word j t).1 = i).filter fun t => u t = 0).card =
      ((univ.filter fun t => (doubleWord word j t).1 = i).filter fun t => u t = 1).card)
    (v : Fin 2 → ℂ) (hv₀ : v 0 ≠ 0) (hv₁ : v 1 ≠ 0) (σ : L →+* ℂ) :
    let P : Matrix (Fin 2) (Fin 2) L := !![a,bar a;b,bar b]
    let Ψ := doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i))
    ∃ (q : Bool × J → (Fin k → Fin 2) → ℚ) (β : ℂ), β ≠ 0 ∧
      (P.map σ * Matrix.diagonal v).det ≠ 0 ∧
      ∀ j b, (∑ a, (q j a : ℂ) * wordTensor (doubleWord word) first
        (fun _ => P.map σ * Matrix.diagonal v) j a b) = β * σ (Ψ j b) := by
  intro P Ψ
  obtain ⟨q,hq⟩ := firstComplexDescent bar hb w₀ hw hn basis a b Φ
  have h : σ P.det * (v 0 * v 1) ≠ 0 :=
    mul_ne_zero ((map_ne_zero σ).mpr hp) (mul_ne_zero hv₀ hv₁)
  refine ⟨q,_,pow_ne_zero (k/2) h,?_,
    firstComplexNorm (doubleWord word) first P hp Ψ q hq bal σ v⟩
  rw [Matrix.det_mul, show (P.map σ).det = σ P.det from (σ.map_det P).symm,
    Matrix.det_diagonal, Fin.prod_univ_two]
  exact h

#print axioms firstComplexActual
end Q484.Crystal.NeroFirstCopy
