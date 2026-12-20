import Q484.Crystal.ExceptionNeroSquareSum
import Q484.Crystal.ExceptionNeroSquareBilinear
import Q484.Crystal.ExceptionNeroSquarePolynomial
import Q484.Crystal.ExceptionNeroSquareIndependent
namespace Q484.Crystal
open Q484.Readout Matrix MvPolynomial

theorem exceptionNeroSquareOutput {d : ℕ} {F : Type} [Field F]
    (R : Matrix (Fin 2) (Fin d) ℚ) (P U : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : ∀ i j, (b i j : ℂ) = P.det^2 *
      (P⁻¹ 0 i * P⁻¹ 1 j + P⁻¹ 1 i * P⁻¹ 0 j))
    (a b' τ : ℂ) (hp : P.det ≠ 0) (hu : U = P * !![a,0;0,b']) (ht : U.det = τ)
    (hn : τ ≠ 0) (W : Fin 3 → Matrix (Fin d) (Fin 2) ℂ)
    (hw : ∀ i, R.map (Rat.castHom ℂ) * W i = U)
    (Q : Matrix (Fin 2) (Fin d) ℂ) (hq : ∀ i, Q * W i = if i = 0 then 1 else 0)
    (α : Fin 3 → F) (v : Fin 3 → Fin 2 → F) (σ : F →+* ℂ)
    (ha : α 0 ≠ 0) (hv : ∀ i, v i ≠ 0)
    (Y : (Fin 3 × Fin 5 → ℂ) → (Fin 2 → Fin d) → ℂ)
    (hY : ∀ z w, Y z w = ∑ i, σ (α i) *
      ((W i).mulVec ((fiveShears (fun j => z (i,j))).mulVec (σ ∘ v i)) (w 0) *
       (W i).mulVec ((fiveShears (fun j => z (i,j))).mulVec (σ ∘ v i)) (w 1))) :
    neroSquarePolynomial α v ≠ 0 ∧ 2*P.det*τ ≠ 0 ∧
    (∀ z, continuousRationalFunctional ℂ (neroSquareFunctional R b) (Y z) =
      (2*P.det*τ) * eval₂Hom σ z (neroSquarePolynomial α v)) ∧
    ∃ z₀ z₁, LinearIndependent ℂ ![Y z₀,Y z₁] := by
  refine ⟨exceptionNeroSquarePolynomial α v σ ha hv, mul_ne_zero (mul_ne_zero (by norm_num) hp) hn, ?_, ?_⟩
  · intro z
    rw [funext (hY z), exceptionNeroSquarePolynomialEval]
    have eq := exceptionNeroSquareSum R b U W hw (2*P.det*τ)
      (exceptionNeroSquareBilinear P U b hb a b' τ hp hu ht) (σ ∘ α)
      (fun i => (fiveShears (fun j => z (i,j))).mulVec (σ ∘ v i))
    simp only [Function.comp_def,mul_assoc] at eq ⊢
    exact eq
  · refine exceptionNeroSquareIndependent W Q hq (σ ∘ α)
      (by simp [ha]) (fun i => σ ∘ v i) ?_ Y hY

    · intro h
      apply hv 0
      funext j
      exact σ.injective (by simpa using congrFun h j)

#print axioms exceptionNeroSquareOutput
end Q484.Crystal



