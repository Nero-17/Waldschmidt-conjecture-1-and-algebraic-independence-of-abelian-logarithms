import Q484.HeightFull.Rank61SingleMatrix
import Q484.HeightComplex.TaylorEmbedded
import Q484.FourierCut.GridPhysical
namespace Q484.HeightGrid
open Q484.Height Q484.FourierCut Q484.Mixed MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d D : ℕ} {F A S : Type} [Field F] [Fintype A]

theorem rank61SinglePath (π : Fin D → Fin d)
    (M : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (keep : ∀ w : Fin d → ℂ, M.transpose.mulVec (w ∘ π) = (B.transpose.mulVec w) ∘ π)
    (p w : Fin d → ℂ) (a : ℂ) :
    (p + ∑ i, (a • w) i • symbolDirections B i) ∘ π =
      p ∘ π + ∑ i, (a • (w ∘ π)) i • symbolDirections M i := by
  funext j
  have h := congrFun (keep (a • w)) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, symbolDirections, ← mul_div_assoc, ← Finset.sum_div]
  rw [add_right_inj]
  congr 1
  simpa only [mul_comm] using h.symm

def rank61SingleFields (π : Fin D → Fin d) (W : Fin D → A → MvPolynomial A F)
    (i : Fin d) (j : A) : MvPolynomial A F :=
  ∑ l : Fin D, if π l = i then W l j else 0

theorem rank61SingleRow (π : Fin D → Fin d)
    (M : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (keep : ∀ w : Fin d → ℂ, M.transpose.mulVec (w ∘ π) = (B.transpose.mulVec w) ∘ π)
    (τ : F →+* ℂ) (W : Fin D → A → MvPolynomial A F) (q : S → MvPolynomial A F)
    (b : (Fin D → ℂ) → A → ℂ) (p : Fin d → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun z => b z j) (p ∘ π))
    (hd : ∀ (z : Fin D → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p ∘ π + ∑ i, (a • z) i • symbolDirections M i) j)
        (∑ i, z i * eval (b (p ∘ π + ∑ l, (t • z) l • symbolDirections M l))
          (MvPolynomial.map τ (W i j))) t)
    (u : S) (J : ℕ) :
    ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      holoMultiDeriv (symbolDirections B) k (fun z => eval (b (z ∘ π)) (MvPolynomial.map τ (q u))) p /
        (∏ j, ((k j).factorial : ℂ)) =
      eval (b (p ∘ π)) (MvPolynomial.map τ (mixedJetPoly (rank61SingleFields π W) q u k)) := by
  intro k _
  refine taylorEmbeddedJet τ (rank61SingleFields π W) q (fun z => b (z ∘ π))
    (symbolDirections B) p ?_ ?_ u k
  · intro j
    have hπ : AnalyticAt ℂ (fun z : Fin d → ℂ => z ∘ π) p := by
      change AnalyticAt ℂ (fun z : Fin d → ℂ => fun i => z (π i)) p
      apply analyticAt_pi_iff.mpr
      intro i
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (π i)).analyticAt _
    exact (ha j).comp (f := fun z : Fin d → ℂ => z ∘ π) hπ
  · intro w j
    filter_upwards [hd (w ∘ π) j] with t ht
    simp only [rank61SinglePath π M B keep p w]
    convert ht using 1
    simp only [rank61SingleFields, map_sum, apply_ite, map_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite, Function.comp_apply]
#print axioms rank61SingleRow
open Q484.Crystal Matrix
theorem rank61SingleRowKeep {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (z : MarkParam I J → ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0) :
    let B := markedIncrementMatrix row col z n hn Ω U hτ
    let π := e.symm ∘ collapseCol ∘ f
    ∀ w : Fin d → ℂ, ((B.submatrix f f)ᵀ)ᵀ *ᵥ (w ∘ π) =
      ((((singleMatrix B).submatrix e e)ᵀ)ᵀ *ᵥ w) ∘ π := by
  intro B π w
  have keep (y : SingleCol I J → ℂ) :
      (singleMatrix B *ᵥ y) ∘ collapseCol = B *ᵥ (y ∘ collapseCol) := by
    rw [singleMatrix_apply]
    unfold B markedIncrementMatrix
    rw [LinearMap.toMatrix'_mulVec]
    funext i
    cases i <;> rfl
  funext i
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
  calc
    _ = (B *ᵥ ((w ∘ e.symm) ∘ collapseCol)) (f i) := by
      simp only [Matrix.mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv f _ _ (fun _ => rfl)
    _ = (singleMatrix B *ᵥ (w ∘ e.symm)) (collapseCol (f i)) :=
      (congrFun (keep (w ∘ e.symm)) (f i)).symm
    _ = _ := by
      symm
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, submatrix_apply, π,
        Equiv.apply_symm_apply]
      refine Fintype.sum_equiv e _ _ ?_
      intro j
      simp only [Equiv.symm_apply_apply]
#print axioms rank61SingleRowKeep
end
end Q484.HeightGrid


