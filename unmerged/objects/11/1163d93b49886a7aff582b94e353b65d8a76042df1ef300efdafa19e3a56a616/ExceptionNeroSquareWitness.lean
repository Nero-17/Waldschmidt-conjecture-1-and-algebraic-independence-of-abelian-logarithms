import Q484.Crystal.ExceptionNeroSquareLift
import Q484.Crystal.ExceptionNeroSquareEmbed
import Q484.Crystal.ExceptionNeroSquareRows

namespace Q484.Crystal
open MvPolynomial

theorem exceptionNeroSquareWitness {N L : Type} [Field N] [NumberField N] [Algebra N ℂ]
    [Field L] [IsAlgClosed L] (τ₀ : N →+* L) (Γ : Fin 3 × Fin 5 → L)
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) N) (X : Matrix (Fin 2) (Fin 2) L)
    (x y w : N) (hw : w^2 = -3) (hxy : x ≠ 0 ∨ y ≠ 0)
    (t s : L) (hs : s ≠ 0) (col : ∀ j, X j 0 = t * τ₀ (![x,y] j))
    (compare : ∀ i, fiveShears (fun j => Γ (i,j)) * τ₀.mapMatrix (A i) =
      !![s,0;0,s⁻¹] * τ₀.mapMatrix (neroSquareTrueMatrices w i) * X) :
    ∃ F : IntermediateField N ℂ, NumberField F ∧
      ∃ (imag : F) (α : Fin 3 → F) (τ : F →+* L), imag^2 = -1 ∧
        algebraMap F ℂ imag = Complex.I ∧ LinearIndependent ℚ (algebraMap F ℂ ∘ α) ∧
        (∀ a, τ (algebraMap N F a) = τ₀ a) ∧
        eval₂Hom τ Γ (neroSquarePolynomial α (fun i j => algebraMap N F (A i j 0))) = 0 := by
  obtain ⟨F,hF,imag,α,hi,hI,ind,zero⟩ := exceptionNeroSquareLift x y w hw hxy
  letI : NumberField F := hF
  obtain ⟨τ,extτ⟩ := exceptionNeroSquareEmbed τ₀ F
  refine ⟨F,hF,imag,α,τ,hi,hI,ind,extτ,?_⟩
  let lift := fun B : Matrix (Fin 2) (Fin 2) N => (algebraMap N F).mapMatrix B
  have compat (B : Matrix (Fin 2) (Fin 2) N) : τ.mapMatrix (lift B) = τ₀.mapMatrix B := by
    ext i j
    exact extτ (B i j)
  let v := fun j => algebraMap N F (![x,y] j)
  have hv (i : Fin 3) (j : Fin 2) :
      (lift (neroSquareTrueMatrices w i)).mulVec v j =
        algebraMap N F ((neroSquareTrueMatrices w i).mulVec ![x,y] j) := by
    change (∑ l, algebraMap N F (neroSquareTrueMatrices w i j l) * algebraMap N F (![x,y] l)) =
      algebraMap N F (∑ l, neroSquareTrueMatrices w i j l * ![x,y] l)
    simp only [map_sum, map_mul]
  refine exceptionNeroSquareRows τ Γ α (fun i => lift (A i))
    (fun i => lift (neroSquareTrueMatrices w i)) X v ?_ t s hs ?_ ?_
  · simp only [hv]
    exact zero
  · intro j
    unfold v
    rw [extτ, col]
  · intro i
    rw [compat, compat]
    exact compare i

#print axioms exceptionNeroSquareWitness
end Q484.Crystal
