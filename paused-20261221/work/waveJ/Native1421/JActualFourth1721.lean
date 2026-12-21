import JActualThird17
namespace Q484.Native1421
theorem fourth17Transport {ι R S Node Emb : Type*}
    [Fintype ι] [DecidableEq ι] [Field R] [CommRing S]
    (τ : R) (M : Node → Emb → Matrix ι ι R)
    (D : Emb → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : τ ≠ 0) (hM : ∀ a ρ, IsUnit (M a ρ).det)
    (hinc : ∀ a ρ, τ • (M a ρ)⁻¹ = D ρ * K a) (σ : R →+* S) :
    ∀ a ρ, σ τ • ((M a ρ).map σ)⁻¹ = (D ρ).map σ * (K a).map σ := by
  refine third17IncrementAcrossEmbeddings τ M D K (isUnit_iff_ne_zero.mpr hτ) ?_ σ
  intro a ρ
  rw [← hinc a ρ, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (hM a ρ)]

theorem fourth21Root {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (v : I → K) (r : Bool → K)
    (h : ∀ c : K, (M + c • Matrix.vecMulVec v v).det = r false - c * r true)
    (hne : r true ≠ 0) :
    r false = M.det ∧ r true = M.det - (M + Matrix.vecMulVec v v).det ∧
    (∀ c : K, (M + c • Matrix.vecMulVec v v).det = 0 ↔ c = r false / r true) ∧
    (∃! c : K, (M + c • Matrix.vecMulVec v v).det = 0) := by
  have hzero : M.det = r false := by simpa using h 0
  have hone : (M + Matrix.vecMulVec v v).det = r false - r true := by simpa using h 1
  have root : ∀ c : K, (M + c • Matrix.vecMulVec v v).det = 0 ↔ c = r false / r true := by
    intro c
    rw [h, sub_eq_zero, eq_div_iff hne, eq_comm]
  refine ⟨hzero.symm, ?_, root, r false / r true, (root _).2 rfl, fun c hc => (root c).1 hc⟩
  rw [hone, hzero]
  ring
end Q484.Native1421
