import JV10Path1720
noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

namespace BoxInputs
variable {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)




theorem transportedDifferenceRank1802 {Y : Type} [Fintype Y] [DecidableEq Y]
    (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (hrc : R * C = 1)
    (A B : Matrix Y Y ℂ) :
    (C * A * R - C * B * R).rank = (A - B).rank := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : R * (C * (A - B) * R) * C = A - B := by
      rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hrc, Matrix.one_mul,
        Matrix.mul_assoc, hrc, Matrix.mul_one]
    calc
      _ = (R * (C * (A - B) * R) * C).rank := congrArg Matrix.rank h.symm
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem weightedPathDifference1802 {ι : Type} (paths : Finset ι) (w v : ι → ℂ)
    (path : ι → List Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let physical := fun r : ι → ℂ => ∑ i ∈ paths, r i • ((path i).map u.data.1).prod
    let moved := fun r : ι → ℂ => ∑ i ∈ paths, r i •
      ((path i).map (fun j => u.R * u.data.1 j * u.C)).prod
    (physical w - physical v).rank = (moved w - moved v).rank := by
  letI := u.finΛ
  letI := u.decΛ
  intro physical moved
  have hw : u.C * moved w * u.R = physical w := weightedPathRecovery1720 u paths w path
  have hv : u.C * moved v * u.R = physical v := weightedPathRecovery1720 u paths v path
  rw [← hw,← hv]
  exact transportedDifferenceRank1802 u.C u.R u.hrc (moved w) (moved v)
end BoxInputs
end Q484.Compression
end
