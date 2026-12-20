import Q484.HeightFull.ChosenSignedFourIndex
import Q484.HeightFull.ChosenSignedFourOmega
import Q484.HeightFull.Rank61SingleDirection
import Q484.HeightFull.Rank61SingleSelect
namespace Q484.HeightGrid
open Q484.CompareFull Q484.NodeVary Q484.Stopping Q484.MovingCompare Q484.Tensor Q484.Upper
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth MvPolynomial Matrix
open scoped Classical
set_option maxHeartbeats 3200000
theorem singleFourSelected24 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {k d N D w m : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (z : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    (ω : ℂ) (c : (Fin k → Col I J) → ℂ)
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), Module.finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : Module.finrank ℚ U < w)
    {b : ℝ} 
    (hne : U ≠ ⊥) {height : ℕ} (hb : (2:ℝ)^height ≤ b)
    (basis : ∃ r : ℕ, ∃ v : Module.Basis (Fin r) ℤ (rationalLattice U),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      U = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)))
    (hclose : Metric.infDist (WithLp.toLp 2 ((ω^k) • (fun u : Fin k → Fin d =>
      tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) c (selectCol ∘ e ∘ u))))
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4))) :
    ∀ g L : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      Four (relabelGroup (g * L) S) (D:ℝ) b m
        (globalFullTransform (fun _ : Fin k =>
          ω • ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix e e)ᵀ)
          (fun v => c (selectCol ∘ e ∘ v))) := by
  intro g L
  rw [globalFullTransform_omega]
  have keep := rank61SelectedIncrement row col z n hn Ω A hA 1
  simp only [one_smul] at keep
  rw [show globalFullTransform (fun _ : Fin k =>
        ((singleMatrix (markedIncrementMatrix row col z n hn Ω A hA)).submatrix e e)ᵀ)
        (fun v => c (selectCol ∘ e ∘ v)) =
      (fun u => tensorAction k (markedIncrementMatrix row col z n hn Ω A hA) c (selectCol ∘ e ∘ u))
      from funext (rank61SingleSelect e _ keep c)]
  exact chosen_signed_four_index hi U hu hne hb basis hclose (g * L)

#print axioms singleFourSelected24
end Q484.HeightGrid
