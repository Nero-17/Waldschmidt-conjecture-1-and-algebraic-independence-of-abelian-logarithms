import Q484.CrystalFull.JetGaussEval
namespace Q484.CrystalFull
open MvPowerSeries

noncomputable def centralRadius {σ : Type*} (ρ : ℝ) (hr : 0 < ρ) :
    JetRadius (Option σ) where
  weight d := by
    classical
    exact if ∀ i, d (some i) = 0 then ρ^(d none) else 0
  zero := by simp
  nonnegative d := by split <;> positivity
  add d e := by
    classical
    simp only [Finsupp.add_apply,Nat.add_eq_zero_iff,forall_and,pow_add]
    split_ifs <;> simp_all

variable {σ I K : Type*} [NormedField K] [IsUltrametricDist K]

theorem central_eval (P : MvPolynomial I K) (g : I → MvPowerSeries (Option σ) K)
    {ρ M A : ℝ} (hr : 0 < ρ) (ha : 1 ≤ A)
    (hp : ∀ d, ‖P.coeff d‖ ≤ M)
    (hg : ∀ i n, ‖coeff (Finsupp.single none n) (g i)‖ * ρ^n ≤ A) (n : ℕ) :
    ‖coeff (Finsupp.single none n) (MvPolynomial.eval₂ C g P)‖ * ρ^n ≤ M * A^P.totalDegree := by
  classical
  have h (i : I) : (centralRadius ρ hr).Bound (g i) A := by
    intro d
    simp only [centralRadius]
    split
    · rename_i hall
      have eq : d = Finsupp.single none (d none) := by
        ext j
        cases j <;> simp [hall]
      exact (congrArg (fun m => ‖coeff m (g i)‖ * ρ^(d none)) eq).le.trans (hg i _)
    · rw [mul_zero]; exact zero_le_one.trans ha
  simpa [centralRadius] using JetRadius.eval P g ha hp h (Finsupp.single none n)

end Q484.CrystalFull
