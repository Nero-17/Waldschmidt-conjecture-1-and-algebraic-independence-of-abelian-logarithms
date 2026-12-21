import JV10BoxPair1720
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



theorem pathTransport1720 (path : List Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    (path.map (fun j => u.R * u.data.1 j * u.C)).prod =
      u.R * (path.map u.data.1).prod * u.C := by
  letI := u.finΛ
  letI := u.decΛ
  induction path with
  | nil => simp only [List.map_nil,List.prod_nil,Matrix.mul_one,u.hrc]
  | cons a path ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih]
    rw [Matrix.mul_assoc (u.R * u.data.1 a) u.C, ← Matrix.mul_assoc u.C,
      ← Matrix.mul_assoc u.C, u.hcr, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

theorem weightedPathRecovery1720 {ι : Type} (paths : Finset ι) (w : ι → ℂ)
    (path : ι → List Ξ) :
    letI := u.finΛ
    letI := u.decΛ
    u.C * (∑ i ∈ paths, w i • ((path i).map (fun j => u.R * u.data.1 j * u.C)).prod) *
      u.R = ∑ i ∈ paths, w i • ((path i).map u.data.1).prod := by
  letI := u.finΛ
  letI := u.decΛ
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,pathTransport1720 u (path i),
    ← Matrix.mul_assoc u.C, ← Matrix.mul_assoc u.C, u.hcr, Matrix.one_mul,
    Matrix.mul_assoc, u.hcr, Matrix.mul_one]
end BoxInputs
end Q484.Compression
end

