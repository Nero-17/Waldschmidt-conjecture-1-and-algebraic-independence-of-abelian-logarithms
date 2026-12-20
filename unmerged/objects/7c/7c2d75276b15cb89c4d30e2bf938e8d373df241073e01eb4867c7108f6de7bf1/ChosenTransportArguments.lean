import Q484.HeightGrid.SamplesMatrix
import Q484.FourierCut.GridPhysical

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.FourierCut Matrix
noncomputable section
variable {I J : Type} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (z : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : U.det ≠ 0)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

theorem chosenTransportLabels (s : ℂ) (p ξ : Fin d → ℂ) :
    let M := s • ((markedIncrementMatrix row col z n hn Ω U hτ).submatrix e e)ᵀ
    let θ := (normalizedEquiv n hn).symm (p ∘ e.symm)
    let v := (normalizedEquiv n hn).symm ((s / ω) • (ξ ∘ e.symm))
    (normalizedEquiv n hn).symm ((p + ∑ i, ξ i • symbolDirections M i) ∘ e.symm) =
      θ + (labelPeriodFrame Ω U.det hτ).symm (markedSampleShear row col z n v) := by
  intro M θ v
  let D := markedIncrementMatrix row col z n hn Ω U hτ
  have he : (p + ∑ i, ξ i • symbolDirections M i) ∘ e.symm =
      p ∘ e.symm + D *ᵥ ((s / ω) • (ξ ∘ e.symm)) := by
    funext j
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, symbolDirections,M,Matrix.smul_apply,transpose_apply, submatrix_apply,
      Equiv.apply_symm_apply,Matrix.mulVec,dotProduct,D]
    congr 1
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    simp only [Equiv.symm_apply_apply]
    ring
  rw [he,map_add]
  unfold D markedIncrementMatrix
  rw [LinearMap.toMatrix'_mulVec]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem chosenTransportArguments {A : Type} [AddCommGroup A] (expE : (ℂ × ℂ) →+ A)
    (s : ℂ) (p ξ : Fin d → ℂ) :
    let M := s • ((markedIncrementMatrix row col z n hn Ω U hτ).submatrix e e)ᵀ
    let θ := (normalizedEquiv n hn).symm (p ∘ e.symm)
    let v := (normalizedEquiv n hn).symm ((s / ω) • (ξ ∘ e.symm))
    complexSampleArguments Ω U.det expE
      ((normalizedEquiv n hn).symm ((p + ∑ i, ξ i • symbolDirections M i) ∘ e.symm)) =
      (θ.1 + v.1,
       fun i => expE (Ω (θ.2.1 i)) + expE (v.2.1 i - (n * v.1) •
         (z (.inl (.inl (i,0))),z (.inl (.inl (i,1))))),
       fun j => Complex.exp (U.det * θ.2.2.1 j) *
         Complex.exp (v.2.2.1 j - z (.inr (col j)) * (v.2.1 (row j)).1 +
           z (.inl (.inl (col j,0))) * (v.2.1 (row j)).2 - n * v.1 * z (.inl (.inr j))),
       fun k => expE (Ω (θ.2.2.2 k)) + expE (v.2.2.2 k)) := by
  intro M θ v
  unfold M
  rw [chosenTransportLabels e row col z n hn Ω U hτ s p ξ]
  exact complexSample_translate Ω U.det hτ row n
    (fun i => (z (.inl (.inl (i,0))),z (.inl (.inl (i,1)))))
    (fun j => z (.inl (.inl (col j,0)))) (fun j => z (.inr (col j)))
    (fun j => z (.inl (.inr j))) expE θ v

#print axioms chosenTransportLabels
#print axioms chosenTransportArguments
end
end Q484.HeightGrid
