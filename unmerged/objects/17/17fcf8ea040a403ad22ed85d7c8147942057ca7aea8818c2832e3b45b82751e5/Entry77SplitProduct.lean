import Q484.Katz.Entry77SplitEval
import Q484.Katz.Entry77FixedProduct
namespace Q484.Katz
open MvPowerSeries
variable {σ F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 1200000
theorem entry77SplitProduct (q : MvPolynomial Entry77Vars F)
    (φ : F →+* MvPowerSeries σ K) (x : Entry77Vars → MvPowerSeries σ K)
    (T : Fin 2 × Fin 3 → MvPowerSeries σ K)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    (J : ℕ) (P R : ℝ) (hr : 0 ≤ R)
    (ha : ∀ m ∈ q.support, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖coeff d (MvPolynomial.eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m))‖ ≤ (2:ℝ)^R)
    (he : ∀ m ∈ q.support, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖coeff d (MvPolynomial.eval₂Hom φ (entry77MovingPoint x) (entry77Moving (F:=F) m)) -
        coeff d (MvPolynomial.eval₂Hom φ T (Q m))‖ ≤ (2:ℝ)^(-40*(P+R/40)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂Hom φ x q) -
      coeff d (∑ m ∈ q.support,
        MvPolynomial.eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m) *
        MvPolynomial.eval₂Hom φ T (Q m))‖ ≤ (2:ℝ)^(-40*P) := by
  rw [entry77SplitEval q φ x]
  exact entry77FixedProduct q.support
    (fun m => MvPolynomial.eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m))
    (fun m => MvPolynomial.eval₂Hom φ (entry77MovingPoint x) (entry77Moving (F:=F) m))
    (fun m => MvPolynomial.eval₂Hom φ T (Q m)) J P R hr ha he d hd
#print axioms entry77SplitProduct
end Q484.Katz
