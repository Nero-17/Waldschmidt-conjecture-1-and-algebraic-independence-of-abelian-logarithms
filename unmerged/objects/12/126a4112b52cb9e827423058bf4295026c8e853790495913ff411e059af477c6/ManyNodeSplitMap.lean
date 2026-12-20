import Q484.JointCrystal.ManyNodeFrameAxes
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (c : Cross I (PairIndex I) ℂ)


def manyNodeSplitB (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) :=
  modeTau⁻¹ • (Ω₀ * Ω.adjugate)

theorem manyNodeSplitMul (h₀ : Ω₀.det = modeTau) :
    Ω₀.adjugate * manyNodeSplitB Ω₀ Ω = Ω.adjugate := by
  rw [manyNodeSplitB,Matrix.mul_smul,← Matrix.mul_assoc,adjugate_mul,h₀,Matrix.smul_mul,
    Matrix.one_mul, inv_smul_smul₀ tau_ne]

def manyNodeSplitPeriods : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => match f.symm i with
    | .fixed _ _ => fullPeriods f Ω₀ b γ i j
    | _ => fullPeriods f Ω b γ i j

def manyNodeSplitBasis :=
  curveBoxBasis f.symm Ω₀.adjugate (manyNodeSplitB Ω₀ Ω) (manyNodeFrameMark b γ) c

theorem manyNodeSplitMap (x : Fin d → ℂ) (i : Col I (PairIndex I)) :
    ((manyNodeSplitBasis f Ω₀ Ω b γ c)ᵀ *ᵥ x) (f i) =
      periodMap Ω₀.adjugate (jetMap (manyNodeSplitB Ω₀ Ω) (manyNodeFrameMark b γ) c (x ∘ f)) i := by
  unfold manyNodeSplitBasis curveBoxBasis
  rw [transpose_transpose]
  let T := periodMatrix Ω₀.adjugate * jetMatrix (manyNodeSplitB Ω₀ Ω) (manyNodeFrameMark b γ) c
  have ht : (T.submatrix f.symm f.symm *ᵥ x) (f i) = (T *ᵥ (x ∘ f)) i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,f.symm_apply_apply]
    simpa only [Function.comp_apply, f.apply_symm_apply] using
      (Equiv.sum_comp f.symm (fun j => T i j * (x ∘ f) j))
  rw [ht]
  unfold T periodMatrix jetMatrix
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]

theorem manyNodeSplitScalar (x : Fin d → ℂ) (hΩ : Ω₀.det = modeTau) :
    ((manyNodeSplitBasis f Ω₀ Ω b γ c)ᵀ *ᵥ x) (f .scalar) = modeTau * x (f .scalar) := by
  rw [manyNodeSplitMap]
  change Ω₀.adjugate.det * x (f .scalar) = _
  simp [Matrix.det_adjugate,hΩ]

#print axioms manyNodeSplitMul
end
end Q484.JointCrystal
