import Q484.Crystal.ExceptionNeroSquareOutput
import Q484.Crystal.ExceptionNeroSquareDual
import Q484.Crystal.ExceptionNeroSquareNodeRead
import Q484.Crystal.ExceptionNeroSquareRebase

namespace Q484.Crystal
open Q484.MixedSlots Q484.Readout MvPolynomial
set_option maxHeartbeats 900000
theorem exceptionNeroSquareTerminal {d : ℕ} {F : Type} [Field F] [CharZero F]
    (E : Fin 3 → Matrix (Fin d) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d) ℚ)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (hr : ∀ i, (R i).det ≠ 0)
    (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U)
    (b : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : ∀ i j, (b i j : ℂ) = B.det^2 *
      (B⁻¹ 0 i * B⁻¹ 1 j + B⁻¹ 1 i * B⁻¹ 0 j))
    (a b' : ℂ) (hB : B.det ≠ 0) (hu : U = B * !![a,0;0,b']) (hn : U.det ≠ 0)
    (α : Fin 3 → F) (V : Fin 3 → Fin d → F) (v : Fin 3 → Fin 2 → F)
    (ha : α 0 ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hV : ∀ i, σ ∘ V i = ((E i).map (Rat.castHom ℂ)).mulVec (σ ∘ v i))
    (e₀ : (Fin 2 → Fin d) → F)
    (he : ∀ w, e₀ w = ∑ i, α i * (V i (w 0) * V i (w 1))) :
    let Y := slotPolynomialSample 2 (neroSquareNode F E P) e₀ σ D
    neroSquarePolynomial α v ≠ 0 ∧ 2*B.det*U.det ≠ 0 ∧
    (∀ z, continuousRationalFunctional ℂ (neroSquareFunctional (∑ i, P i) b) (Y z) =
      (2*B.det*U.det) * eval₂Hom σ z (neroSquarePolynomial α v)) ∧
    (∃ z₀ z₁, LinearIndependent ℂ ![Y z₀,Y z₁]) ∧
    (∀ z, Y z ∈ Submodule.span ℂ (Set.range fun t : Σ _ : Fin 3, Fin 3 =>
      fun i => (neroSquareBasis (fun j => E j * R j) t.1 t.2 i : ℂ))) := by
  intro Y
  obtain ⟨hw,hq⟩ := exceptionNeroSquareDual E P hp U hn
  have hY := exceptionNeroSquareNodeRead E P hp σ D U hD α V v hV e₀ he
  obtain ⟨hf,hβ,hread,hi⟩ := exceptionNeroSquareOutput (∑ i, P i) B U b hb a b' U.det
    hB hu rfl hn (fun i => (E i).map (Rat.castHom ℂ) * U) hw
    (U⁻¹ * (P 0).map (Rat.castHom ℂ)) hq α v σ ha hv Y hY
  refine ⟨hf,hβ,hread,hi,?_⟩
  apply exceptionNeroSquareSample (neroSquareNode F E P) e₀ σ D
    (fun j => E j * R j) α V he
  intro z i
  apply exceptionNeroSquareRebase E R hr i
  exact exceptionNeroSquareNodeImage E P hp σ D (fun _ => U) hD V
    (fun j => ⟨σ ∘ v j,hV j⟩) z i

#print axioms exceptionNeroSquareTerminal
end Q484.Crystal
