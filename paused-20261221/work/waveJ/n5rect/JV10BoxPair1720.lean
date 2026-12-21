import Q484.Compression.AssembleBox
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


theorem pairTransport1720 (a b : Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let transfer := fun j : Ξ => u.R * u.data.1 j * u.C
    transfer a * transfer b = u.R * (u.data.1 a * u.data.1 b) * u.C ∧
    u.C * (transfer a * transfer b) * u.R = u.data.1 a * u.data.1 b := by
  letI := u.finΛ
  letI := u.decΛ
  intro transfer
  have pair : transfer a * transfer b = u.R * (u.data.1 a * u.data.1 b) * u.C := by
    dsimp only [transfer]
    rw [Matrix.mul_assoc (u.R * u.data.1 a) u.C, ← Matrix.mul_assoc u.C,
      ← Matrix.mul_assoc u.C, u.hcr, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨pair,?_⟩
  rw [pair, ← Matrix.mul_assoc u.C, ← Matrix.mul_assoc u.C, u.hcr, Matrix.one_mul,
    Matrix.mul_assoc, u.hcr, Matrix.mul_one]

theorem pairBack1720 (a b : Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    u.C * ((u.R * u.data.1 a * u.C) * (u.R * u.data.1 b * u.C)) * u.R =
      u.data.1 a * u.data.1 b :=
  (pairTransport1720 u a b).2
theorem pairReturn1720 (a b : Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    let transfer := fun j : Ξ => u.R * u.data.1 j * u.C
    u.R * (u.C * (transfer a * transfer b) * u.R) * u.C = transfer a * transfer b := by
  letI := u.finΛ
  letI := u.decΛ
  intro transfer
  rw [← Matrix.mul_assoc u.R, ← Matrix.mul_assoc u.R, u.hrc, Matrix.one_mul,
    Matrix.mul_assoc, u.hrc, Matrix.mul_one]
end BoxInputs
end Q484.Compression
end

