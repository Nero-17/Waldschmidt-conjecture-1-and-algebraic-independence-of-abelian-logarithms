import Q484.HeightFull.RankStopSectionConstants
import Q484.HeightFull.RankStopSectionLeft

namespace Q484.CompareFull.Split
open Q484.Height.ComplexFactor Q484.Signed.Direct Q484.Crystal Q484.HeightGrid Matrix Filter
open scoped Classical
variable {I J : Type} {d : ℕ}

theorem rankStopSectionMatrixConstants (n : ℂ) (hn : n ≠ 0) (ix : Fin d ≃ Col I J)
    (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (D V : Matrix (Fin d) (Fin d) ℂ)
    (hMdef : ∀ i, M i = D) (inv : ∀ i, V * M i = 1)
    (seq : ℕ → ℕ) (grow : Tendsto seq atTop atTop) :
    let V₁ := V * Matrix.diagonal (fun i => (chosenColumnFactor n (ix i))⁻¹)
    ∀ᶠ i in atTop, V₁ * sectionMatrix n ix (M i) = 1 ∧
      1 ≤ (seq i : ℝ) ∧ (∀ x y, ‖sectionMatrix n ix (M i) x y‖ ≤ (seq i : ℝ)) ∧
      (∀ x y, ‖V₁ x y‖ ≤ (seq i : ℝ)) := by
  intro V₁
  have nz (i : Fin d) : chosenColumnFactor n (ix i) ≠ 0 := by
    cases ix i <;> simp [chosenColumnFactor,hn]
  have iden : Matrix.diagonal (fun i => (chosenColumnFactor n (ix i))⁻¹) *
      Matrix.diagonal (fun i => chosenColumnFactor n (ix i)) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [nz, diagonal_one]
  have lim : Tendsto (fun i => (seq i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have bound (A : Matrix (Fin d) (Fin d) ℂ) :
      ∀ᶠ i in atTop, ∀ x y, ‖A x y‖ ≤ (seq i : ℝ) := by
    exact eventually_all.mpr fun x => eventually_all.mpr fun y =>
      lim.eventually (eventually_ge_atTop ‖A x y‖)
  filter_upwards [lim.eventually (eventually_ge_atTop 1), bound (sectionMatrix n ix D),
    bound V₁] with i hi hM hV
  refine ⟨?_,hi,by rw [hMdef i]; exact hM,hV⟩
  unfold V₁ sectionMatrix
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), iden, one_mul, inv i]

#print axioms rankStopSectionMatrixConstants
end Q484.CompareFull.Split
