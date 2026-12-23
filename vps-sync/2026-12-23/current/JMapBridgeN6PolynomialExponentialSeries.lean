import JMapBridgeN6FiniteExponentialSeries
import JMapBridgeN6ChartRoundedJetSeries

namespace Q484.Arch
open MvPolynomial
open scoped Classical

theorem n6PolynomialExponentialSeries {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (rad : ℝ) :
    ∃ a, N6JetRadiusSeries rad a
      (fun x => Complex.exp (eval (fun i => (rad : ℂ) * x i) P)) := by
  let p : ↥P.support → Fin d → ℕ := fun m i => m.val i
  let c : ↥P.support → ℂ := fun m => P.coeff m.val
  have he : (fun x : Fin d → ℂ => Complex.exp (eval (fun i => (rad : ℂ) * x i) P)) =
      (fun x => Complex.exp (∑ m : ↥P.support, c m * ∏ i, ((rad : ℂ) * x i) ^ p m i)) := by
    funext x
    apply congrArg Complex.exp
    rw [MvPolynomial.eval_eq']
    exact (Finset.sum_attach P.support (fun m =>
      P.coeff m * ∏ i, ((rad : ℂ) * x i) ^ m i)).symm
  rw [he]
  exact n6FiniteExponentialSeries p c rad

/- N6Jet, TeX 868: at the original exponential factor of the two truncations,
   supply the actual polynomial chart W, the two exponents Z,Y and their common
   radius rad. Use this series on the same chart as n6ChartRoundedJetSeries.
   The series for f, its product with this factor and the geometric chart
   identifications remain to be supplied at the boundary estimate. -/
theorem n6ChartPolynomialExponentialSeries {σ : Type*} {d : ℕ}
    (W : σ → MvPolynomial (Fin d) ℂ) (Z Y : MvPolynomial σ ℂ) (rad : ℝ) :
    let chart := fun (x : Fin d → ℂ) i => eval (fun k => (rad : ℂ) * x k) (W i)
    ∃ a, N6JetRadiusSeries rad a
      (fun x => Complex.exp (eval (chart x) Z + eval (chart x) Y)) := by
  intro chart
  have he : (fun x => Complex.exp (eval (chart x) Z + eval (chart x) Y)) =
      (fun x : Fin d → ℂ => Complex.exp
        (eval (fun i => (rad : ℂ) * x i) (bind₁ W (Z + Y)))) := by
    funext x
    apply congrArg Complex.exp
    rw [← map_add]
    exact (show eval (fun i => (rad : ℂ) * x i) (bind₁ W (Z + Y)) =
        eval (chart x) (Z + Y) from
      eval₂Hom_bind₁ (RingHom.id ℂ) (fun i => (rad : ℂ) * x i) W (Z + Y)).symm
  rw [he]
  exact n6PolynomialExponentialSeries (bind₁ W (Z + Y)) rad

#print axioms n6PolynomialExponentialSeries
#print axioms n6ChartPolynomialExponentialSeries
end Q484.Arch
