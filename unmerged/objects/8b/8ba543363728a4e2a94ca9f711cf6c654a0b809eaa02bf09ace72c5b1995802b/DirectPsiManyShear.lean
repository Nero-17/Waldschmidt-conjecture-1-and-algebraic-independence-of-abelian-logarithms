import Q484.SignedFull.DirectPsiRawShear
import Q484.SignedFull.DirectPsiManyGeneratorCosts
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J K F : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [DecidableEq (Col I J)] [Fintype (Col I J)] [Fintype J] [DecidableEq J]
theorem psiManyShear {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (σ : F →+* K) (z : MarkParam I J → K) (n : ℕ) (g₂ : PsiAxis I → F)
    (hz : ∀ i, ‖z i‖ ≤ 1) (p : ℕ) [hp : Fact p.Prime]
    (hg : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3) :
    let W' := fun i j => ∑ t, C (shearMatrix row col z t (e i)) *
      MvPolynomial.map σ (chosenManyGeneratorField (n:F) g₂ t j)
    (∀ i j, (W' i j).totalDegree ≤ 2) ∧
    (∀ i j m, ‖(W' i j).coeff m‖ ≤ Real.exp (9*Real.log p)) := by
  intro W'
  constructor
  · exact fun i j => (psiRawShear e row col σ z n (g₂ (chosenAxisOfGen j)) hz).1 i j
  intro i j m
  refine ((psiRawShear e row col σ z n (g₂ (chosenAxisOfGen j)) hz).2 i j m).trans
    (Real.exp_le_exp.mpr ?_)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  rw [map_div₀,map_ofNat]
  have hh := Real.log_le_log (by positivity : 0 < max 1 ‖σ (g₂ (chosenAxisOfGen j)) / 2‖)
    (max_le (one_le_pow₀ (one_le_pow₀ hp1)) (hg _))
  rw [Real.log_pow,Real.log_pow] at hh
  exact hh.trans_eq (by norm_num <;> ring)
#print axioms psiManyShear
end Q484.Signed.Direct

