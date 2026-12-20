import Q484.Crystal.ExceptionNeroSquareAct
import Q484.Crystal.ExceptionNeroSquareSample

namespace Q484.Crystal
open MvPolynomial Q484.MixedSlots
noncomputable section

variable {d₀ : ℕ} {F : Type} [Field F] [CharZero F]
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)

def neroSquareNode (F : Type) [Field F] [CharZero F]
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ) :
    Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin 3 × Fin 5) F) :=
  neroSquareBlock (fun a => (E a).map (fun q => C (q : F)))
    (fun a => (P a).map (fun q => C (q : F)))
    (fun a => neroSquareShears (fun j => X (a,j)))

theorem exceptionNeroSquareNode
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    {K : Type} [Field K] [CharZero K] (σ : F →+* K) (z : Fin 3 × Fin 5 → K) (j : Fin 3) :
    (neroSquareNode F E P).map (eval₂Hom σ z) * (E j).map (Rat.castHom K) =
      (E j).map (Rat.castHom K) * fiveShears (fun b => z (j,b)) := by
  have lift (i j : Fin 3) :
      (P i).map (Rat.castHom K) * (E j).map (Rat.castHom K) =
        if i = j then 1 else 0 := by
    rw [← Matrix.map_mul, hp]
    split <;> ext x y <;> by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  have const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
      (A.map (fun q => C (q : F))).map (eval₂Hom σ z) = A.map (Rat.castHom K) := by
    ext r s
    simp [Matrix.map_apply]
  rw [neroSquareNode, exceptionNeroSquareBlockMap]
  simp only [const, exceptionNeroSquareShears, eval₂Hom_X']
  exact exceptionNeroSquareBlock _ _ _ lift j

theorem exceptionNeroSquareNodeImage
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (σ : F →+* ℂ) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U i)
    (V : Fin 3 → Fin d₀ → F)
    (hV : ∀ i, ∃ v : Fin 2 → ℂ, σ ∘ V i = ((E i).map (Rat.castHom ℂ)).mulVec v) :
    ∀ z : Fin 3 × Fin 5 → ℂ, ∀ i, ∃ u : Fin 2 → ℂ,
      (D * (neroSquareNode F E P).map (eval₂Hom σ z)).mulVec (σ ∘ V i) =
        ((E i).map (Rat.castHom ℂ)).mulVec u := by
  intro z i
  obtain ⟨v,hv⟩ := hV i
  refine ⟨(U i * fiveShears (fun b => z (i,b))).mulVec v, ?_⟩
  rw [hv, Matrix.mulVec_mulVec, Matrix.mul_assoc, exceptionNeroSquareNode E P hp σ z i,
    ← Matrix.mul_assoc, hD, Matrix.mul_assoc, Matrix.mulVec_mulVec]

#print axioms exceptionNeroSquareNode
#print axioms exceptionNeroSquareNodeImage
end
end Q484.Crystal
