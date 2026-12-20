import Q484.MixedSlots.ThreeGridCommonRawN6
import Q484.Local.WaveShear

namespace Q484.ChartPhysical
open Q484.Local
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private theorem reindexedNormN6 (π : Equiv.Perm X)
    (a b : EuclideanSpace ℂ X) (h : ∀ x, a x = b (π x)) : ‖a‖ = ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv π _ _ fun x => by rw [h]

theorem threeGridReindexedNormN6 (π : Equiv.Perm X) (A : Matrix X X ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (waveShear π A)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ X := WithLp.toLp 2 (fun i => x (π.symm i))
  have hn : ‖x‖ = ‖y‖ := reindexedNormN6 π x y (by intro i; simp [y])
  rw [hn]
  refine le_trans (le_of_eq (reindexedNormN6 π _ ((Matrix.toEuclideanCLM (𝕜 := ℂ) A) y) ?_))
    (ContinuousLinearMap.le_opNorm _ y)
  intro i
  change (∑ j, A (π i) (π j) * x j) = ∑ j, A (π i) j * y j
  rw [← Equiv.sum_comp π (fun j => A (π i) j * y j)]
  simp [y]

theorem threeGridReindexedBoxN6 (π : Equiv.Perm X) (A err : Matrix X X ℂ)
    (inv : Matrix Y X ℂ) (basis : Matrix X Y ℂ) (B Z : Matrix Y Y ℂ)
    (hi : inv * basis = 1) (he : inv * (A - err) * basis = B + Z) :
    let inv' := inv.submatrix (Equiv.refl Y) π
    let basis' := basis.submatrix π (Equiv.refl Y)
    inv' * basis' = 1 ∧ inv' * (waveShear π A - waveShear π err) * basis' = B + Z ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (waveShear π err)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ := by
  intro inv' basis'
  have mul (C : Matrix Y X ℂ) :
      C.submatrix (Equiv.refl Y) π * basis' = C * basis := by
    ext i j
    exact Equiv.sum_comp π (fun k => C i k * basis k j)
  have left : inv' * (waveShear π A - waveShear π err) =
      (inv * (A - err)).submatrix (Equiv.refl Y) π := by
    ext i j
    exact Equiv.sum_comp π (fun k => inv i k * (A - err) k (π j))
  exact ⟨(mul inv).trans hi, by rw [left,mul,he],threeGridReindexedNormN6 π err⟩

#print axioms threeGridReindexedBoxN6
end Q484.ChartPhysical
