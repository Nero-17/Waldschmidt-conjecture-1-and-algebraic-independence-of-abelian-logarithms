import Q484.JointCrystal.ManyMove
import Q484.JointCrystal.ManyMatrixBound
import Q484.CrystalFull.ManyStage

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull
attribute [local instance] primeFact
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem manyUniformMove (h : ℕ) (F : Frame ℂ) (U : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det) :
    ∃ tests : Finset (Fin 5 → ℤ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (D : ℕ) (W : Submodule ℂ (Words σ h → ℂ)),
      ReductionWindow d (GoodPlace d) h W tests →
      ∀ (x : Words σ h → ℂ), x ∈ W → ∀ ε : ℝ,
      (∀ i, ‖x i - pairColumn h F U i‖ ≤ ε) →
      ∀ y : ManyNode σ D, ∃ z ∈ W, ∀ i,
      ‖z i - pairColumn h F (fun s => F * manyNodeMatrix ℂ y s) i‖ ≤
        ((Fintype.card (Words σ h) : ℝ)*(C*((D:ℝ)+1)^5)^(2*h))^Fintype.card σ * ε := by
  obtain ⟨tests,ht⟩ := many_left_tests σ h
  choose c cp cb using fun s => manyNodeMatrix_bound F (U s)
  let C := 1 + ∑ s, c s
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (cp i).le)
  refine ⟨tests,C,hc,?_⟩
  intro D W M x hx ε err y
  have hd : 1 ≤ ((D:ℝ)+1)^5 := one_le_pow₀ (by simp)
  refine manyMoveApprox F U (manyNodeMatrix ℂ y) hf he (manyNodeMatrix_det ℂ y) W
    (ht W ?_) (one_le_mul_of_one_le_of_one_le hc hd) ?_ x hx err
  · intro s z hz
    exact left_stable d M.v M.a W M.gen M.eqs M.S M.prime M.good M.stable s z (M.small s z hz)
  · intro s i j
    refine (cb s y s i j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Finset.single_le_sum (f := c) (fun i _ => (cp i).le)
      (Finset.mem_univ s)).trans (le_add_of_nonneg_left zero_le_one)

end Q484.JointCrystal

