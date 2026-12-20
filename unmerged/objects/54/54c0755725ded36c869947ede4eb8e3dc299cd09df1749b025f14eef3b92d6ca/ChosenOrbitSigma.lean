import Q484.SignedFull.ScalarContract
import Q484.HeightFull.ChosenPostRegisters

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Tensor Q484.Smooth
open scoped Classical

theorem chosenOrbitSigma {I J X Y F L Z : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X]
    (r : ℕ) (w : Z → ℕ → F) (corr : Z → Matrix X X F)
    (out : Matrix Y X F) (input : Matrix X Y F)
    (rank bits u M T : ℕ) (B : ℝ)
    (hw : ∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits)
    (hr : ∀ t (τ : F →+* ℂ), ((corr t).map τ).rank ≤ rank)
    (hc : ∀ t (τ : F →+* ℂ) i k, ‖τ (corr t i k)‖ ≤ (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (ho : ∀ τ : F →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hi : ∀ τ : F →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hB : (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*u+2*M+T+1) + 2 / (2 : ℝ)^bits) ≤ B)
    (hM : 2^M + 2 / (2 : ℝ)^bits ≤ B) :
    let left : Word I J r → Matrix Y X F := fun b => if b = (fun _ => .scalar) then out else 0
    directionEndpoint r left = out ∧
    (∀ (φ : F →ₐ[L] ℂ) t, ((corr t).map (φ.restrictScalars ℚ)).rank ≤ rank) ∧
    (∀ (φ : F →ₐ[L] ℂ) t j, ‖φ.restrictScalars ℚ (w t j)‖ ≤ B) ∧
    (∀ (φ : F →ₐ[L] ℂ) t i j, ‖φ.restrictScalars ℚ (corr t i j)‖ ≤ B) ∧
    (∀ (φ : F →ₐ[L] ℂ) b l j, ‖φ.restrictScalars ℚ (left b l j)‖ ≤ B) ∧
    (∀ (φ : F →ₐ[L] ℂ) i j, ‖φ.restrictScalars ℚ (input i j)‖ ≤ B) := by
  intro left
  refine ⟨scalarDirectionEndpoint r out,fun φ t => hr t φ.toRingHom,
    fun φ t j => (hw t j φ.toRingHom).trans ((add_le_add_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) _).trans hM),
    fun φ t i j => (hc t φ.toRingHom i j).trans hB,?_,fun φ i j => (hi φ.toRingHom i j).trans hM⟩
  intro φ b l j
  unfold left
  split
  · exact (ho φ.toRingHom l j).trans hM
  · simp only [Matrix.zero_apply,map_zero,norm_zero]
    exact le_trans (by positivity) hM

#print axioms chosenOrbitSigma
end Q484.HeightGrid
