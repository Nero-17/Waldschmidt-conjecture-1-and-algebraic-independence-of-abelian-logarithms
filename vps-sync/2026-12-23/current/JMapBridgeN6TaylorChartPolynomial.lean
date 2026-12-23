import Q484.Arch.SectionPolynomial
import JMapBridgeN6PaperRoundedJetOperator

namespace Q484.PackSeven
open Q484.Arch MvPolynomial

/- N6Taylor 在选整前按图给出 S、Z、Y 和同一 M。将下面的 P 逐图传给
   n6PaperRoundedJetOperator，结合实际图的次数预算消去 hP。
   以真实坐标代入 chart，把 s、z、y 识别为相应求值后，第二项直接消去
   trunc = reprP 的假设，限制到单位环面即可。 -/
theorem n6TaylorChartPolynomial {σ : Type*} (S Z Y : MvPolynomial σ ℂ) (M : ℕ) :
    let P := S * (expPolynomial Z M * expPolynomial Y M)
    let poly := fun u : ℂ => ∑ k ∈ Finset.range M, u ^ k / (k.factorial : ℂ)
    P.totalDegree ≤ S.totalDegree + M * (Z.totalDegree + Y.totalDegree) ∧
    ∀ {α : Type*} (chart : α → σ → ℂ),
      let s := fun x => eval (chart x) S
      let z := fun x => eval (chart x) Z
      let y := fun x => eval (chart x) Y
      let trunc := fun x => s x * (poly (z x) * poly (y x))
      ∀ x, trunc x = eval (chart x) P := by
  intro P poly
  constructor
  · rw [Nat.mul_add]
    exact (MvPolynomial.totalDegree_mul S _).trans
      (Nat.add_le_add (le_refl S.totalDegree)
        ((MvPolynomial.totalDegree_mul (expPolynomial Z M) (expPolynomial Y M)).trans
          (Nat.add_le_add (expPolynomial_totalDegree Z M) (expPolynomial_totalDegree Y M))))
  · intro α chart s z y trunc x
    simp only [P, map_mul, eval_expPolynomial, trunc, s, z, y, poly]

#print axioms n6TaylorChartPolynomial
end Q484.PackSeven
