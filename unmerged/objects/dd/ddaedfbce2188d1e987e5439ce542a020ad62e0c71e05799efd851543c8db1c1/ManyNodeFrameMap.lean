import Q484.HeightComplex.FactorModeTwist
import Q484.JointCrystal.CurveBoxBasis
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (c : Cross I (PairIndex I) ℂ)

def manyNodeFrameMark : MarkIndex I (PairIndex I) → ℂ :=
  Sum.elim (fun p => b p.1 p.2) γ

def manyNodeFrameBasis :=
  curveBoxBasis f.symm Ω.adjugate 1 (manyNodeFrameMark b γ) c

theorem manyNodeFrameMap (x : Fin d → ℂ) (i : Col I (PairIndex I)) :
    ((manyNodeFrameBasis f Ω b γ c)ᵀ *ᵥ x) (f i) =
      periodMap Ω.adjugate (jetMap 1 (manyNodeFrameMark b γ) c (x ∘ f)) i := by
  unfold manyNodeFrameBasis curveBoxBasis
  rw [transpose_transpose]
  let T := periodMatrix Ω.adjugate * jetMatrix 1 (manyNodeFrameMark b γ) c
  have ht : (T.submatrix f.symm f.symm *ᵥ x) (f i) = (T *ᵥ (x ∘ f)) i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,f.symm_apply_apply]
    simpa only [Function.comp_apply, f.apply_symm_apply] using
      (Equiv.sum_comp f.symm (fun j => T i j * (x ∘ f) j))
  rw [ht]
  unfold T periodMatrix jetMatrix
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]

theorem manyNodeFrameScalar (x : Fin d → ℂ) (hΩ : Ω.det = modeTau) :
    ((manyNodeFrameBasis f Ω b γ c)ᵀ *ᵥ x) (f .scalar) = modeTau * x (f .scalar) := by
  rw [manyNodeFrameMap]
  change Ω.adjugate.det * x (f .scalar) = _
  simp [Matrix.det_adjugate,hΩ]

#print axioms manyNodeFrameMap
end
end Q484.JointCrystal
