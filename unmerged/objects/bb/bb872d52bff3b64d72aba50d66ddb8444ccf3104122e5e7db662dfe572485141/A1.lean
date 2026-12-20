import Q484.AddChange.GlobalIdeal
import Q484.PositiveSection.LetterRates
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.GlobalShiftJointField
import Q484.Criterion.DiscYScale

namespace Q484.Main
open Q484.PositiveSection Q484.Smooth Q484.Scales Q484.Corners Q484.Compression
open NumberField Filter

/-- The identity slot records the correction itself. A single ideal,
raised to the number of registers, clears every repeated diagonal block. -/
theorem jet_corr_budget {Base K : Type} [Field Base] [NumberField Base]
    [Field K] [NumberField K] [Algebra Base K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (Λ T R : Type) [DecidableEq Λ] [DecidableEq T] [Fintype R]
    {G Ξ : Type} [Fintype G] [DecidableEq G] {d J : ℕ}
    [DecidableEq (JetIndex d J)]
    (Z : Ξ → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    {W H : ℝ} (rate : letterRates p place W (fun i : Option Ξ => Option.elim i 1 Z * U))
    (hb : (Fintype.card R : ℝ) * (W * Real.log 2) ≤ H) :
    let corr := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))
    ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧ normalizedLogNorm den ≤ H ∧
      (∀ i j, IdealClears den (corr i j)) ∧
      ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Real.exp H := by
  intro corr
  obtain ⟨_,ha,D,hD,hcost,hclear⟩ := rate
  have h := Q484.AddChange.global_ideal (fun _ : R => D) (W * Real.log 2)
    (fun _ => hD) (fun _ => hcost)
  refine ⟨_,h.1,h.2.1.trans hb,?_,?_⟩
  · have hh : ∀ i j, IdealClears D (U i j) := by
      simpa only [Option.elim_none, Matrix.one_mul] using hclear none
    rintro ⟨l,i⟩ ⟨l',j⟩
    by_cases he : l = l'
    · subst l'
      simpa [corr, globalBlocks, Matrix.blockDiagonal_apply] using
        globalShiftJointField_clears T (fun _ : R => U) (fun _ => D) (fun _ => hh) i j
    · simp only [corr, globalBlocks, Matrix.submatrix_apply, Prod.swap_prod_mk,
        Matrix.blockDiagonal_apply, if_neg he]
      exact fun _ _ => ⟨0, by simp⟩
  · intro τ
    have hh : ∀ i j, ‖τ (U i j)‖ ≤ (2:ℝ)^W := by
      simpa only [Option.elim_none, Matrix.one_mul] using ha τ none
    have bound : (∏ _ : R, (2:ℝ)^W) ≤ Real.exp H := by
      rw [Finset.prod_const, Finset.card_univ, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        ← Real.exp_nat_mul, mul_comm (Real.log 2)]
      exact Real.exp_le_exp.mpr hb
    rintro ⟨l,i⟩ ⟨l',j⟩
    by_cases he : l = l'
    · subst l'
      simpa [corr, globalBlocks, Matrix.blockDiagonal_apply] using
        (globalShiftJointField_bound T (fun _ : R => U) τ (fun _ => (2:ℝ)^W)
          (fun _ => by positivity) (fun _ => hh) i j).trans bound
    · simp [corr, globalBlocks, Matrix.blockDiagonal_apply, he, (Real.exp_pos H).le]

end Q484.Main
#print axioms Q484.Main.jet_corr_budget
