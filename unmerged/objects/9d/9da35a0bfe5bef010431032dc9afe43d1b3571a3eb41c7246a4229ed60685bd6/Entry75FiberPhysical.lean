import Q484.Katz.Entry75FiberDirection
namespace Q484.NodeVary
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.CompareFull Q484.HeightGrid
open MvPolynomial Matrix Q484.Smooth Q484.CrystalFull Q484.Height.ComplexFactor
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem entry75FiberPhysical {K I J ι κ : Type} [Field K] [NumberField K]
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    {d k : ℕ} (ix : Fin d ≃ Col ι κ) (lift : Option (Col ι κ) → MarkParam I J)
    (φ : K →+* ℂ) (y : MarkParam I J → K)
    (U B H : Frame ℂ) (mp n : MarkIndex ι κ → ℂ) (c c₀ : Cross ι κ ℂ)
    (hb : B.det = 1)
    (hz : ∀ i, φ (y (lift (some i))) =
      ((jetMatrix B mp c).adjugate *ᵥ (jetMatrix H n c₀ *ᵥ jetDirection ι κ ℂ)) i) :
    let M := ((periodMatrix U * jetMatrix B mp c).submatrix ix ix)ᵀ
    globalFullTransform (fun _ : Fin k => M) (fun i =>
      φ (MvPolynomial.eval y ((jinDirectionData ix lift k K).coeff i))) =
      Q484.Readout.pureCoordinates k (rawFrame U B mp ∘ ix) -
        φ (y (lift none)) • Q484.Readout.pureCoordinates k (rawFrame U H n ∘ ix) := by
  intro M
  have act (x : Col ι κ → ℂ) : Mᵀ *ᵥ (x ∘ ix) =
      (periodMatrix U *ᵥ (jetMatrix B mp c *ᵥ x)) ∘ ix := by
    unfold M
    rw [transpose_transpose,mulVec_mulVec]
    funext i
    exact ix.sum_comp (fun j => (periodMatrix U * jetMatrix B mp c : Matrix (Col ι κ) (Col ι κ) ℂ) (ix i) j * x j)
  have hj : (fun i => φ (jetDirection ι κ K (ix i))) = jetDirection ι κ ℂ ∘ ix := by
    funext i
    simp only [Function.comp_apply]
    cases ix i <;> simp only [jetDirection,Matrix.one_apply] <;> (try split_ifs) <;> simp
  have he : (fun i => φ (y (lift (some (ix i))))) =
      ((jetMatrix B mp c).adjugate *ᵥ (jetMatrix H n c₀ *ᵥ jetDirection ι κ ℂ)) ∘ ix :=
    funext fun i => hz (ix i)
  rw [entry75FiberDirection]
  dsimp only
  rw [hj,he,act,act,jetDirection_image,adjugate_orbit,jetMatrix_det B mp c hb,one_smul,
    jetDirection_image]

#print axioms entry75FiberPhysical
end Q484.NodeVary
