import Q484.MixedSlots.ThreeGridDSlotN7
import Q484.MixedSlots.ThreeGridFirstReadN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.FourierCut Q484.Tensor
open scoped Matrix Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {d : ℕ}
    (e : Coord I J ≃ Fin d)
    (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
include hΩ

theorem threeGridDPhysicalN7 (K : Matrix (Fin d) (Fin d) ℂ)
    (i : Label I J) (j : Fin d) :
    let δ := 2 * Real.pi * Complex.I
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    (Ω₀ i).mulVec (fun b => symbolDirections (D * K)ᵀ j (threeGridDSlotN7 e i b)) =
      fun b => K (threeGridDSlotN7 e i b) j := by
  let δ : ℂ := 2 * Real.pi * Complex.I
  have hδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
  let v := fun b => K (threeGridDSlotN7 e i b) j
  have hv : (fun b => symbolDirections (D * K)ᵀ j (threeGridDSlotN7 e i b)) =
      ((Ω₀ i)⁻¹).mulVec v := by
    funext b
    change D.mulVec (fun a => K a j) (threeGridDSlotN7 e i b) / δ = _
    rw [show D = receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹) from rfl,
      threeGridDMulVecN7, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hδ
  change (Ω₀ i).mulVec (fun b => symbolDirections (D * K)ᵀ j (threeGridDSlotN7 e i b)) = v
  rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hΩ i), Matrix.one_mulVec]

theorem threeGridDJetN7 {E : Type} [Field E]
    (ev : MvPolynomial (Label I J × Fin 5) E →+* ℂ)
    (z wdir : Label I J → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (hread : ∀ i x, ![z i x, wdir i x] =
      (Ω₀ i).mulVec (fun b => x (threeGridDSlotN7 e i b))) :
    let δ := 2 * Real.pi * Complex.I
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    let P := receivePolynomial e (receiveShears E)
    let M := (D * P.map ev)ᵀ
    (∀ i j, z i (symbolDirections M j) = ev (P (threeGridDSlotN7 e i 0) j)) ∧
    (∀ i j, wdir i (symbolDirections M j) = ev (P (threeGridDSlotN7 e i 1) j)) := by
  intro δ D P M
  have h (i : Label I J) (j : Fin d) :=
    (hread i (symbolDirections M j)).trans (threeGridDPhysicalN7 e Ω₀ hΩ (P.map ev) i j)
  exact ⟨fun i j => congrFun (h i j) 0, fun i j => congrFun (h i j) 1⟩

#print axioms threeGridDPhysicalN7
#print axioms threeGridDJetN7
end
end Q484.Crystal.NeroFirstCopy
