import Q484.Katz.Entry77Recombine
import Q484.Katz.Entry77FixedBudget
namespace Q484.Katz
open MvPowerSeries
variable {σ F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
theorem entry77RecombineBound (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    (φ : F →+* K) (x y : Entry77Vars → MvPowerSeries σ K)
    (hfix : entry77FixedPoint x = entry77FixedPoint y)
    (J : ℕ) (P A C₀ : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C₀)
    (hq : ∀ m ∈ q.support, ‖φ (q.coeff m)‖ ≤ (2:ℝ)^A)
    (hx : ∀ i (d : σ →₀ ℕ), d.degree ≤ J →
      ‖coeff d (entry77FixedPoint x i)‖ ≤ (2:ℝ)^(C₀*((d.degree:ℝ)+1)))
    (he : ∀ m ∈ q.support, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖coeff d (MvPolynomial.aeval (entry77MovingPoint x) (MvPolynomial.map φ (entry77Moving (F:=F) m))) -
        coeff d (MvPolynomial.aeval (entry77MovingPoint y) (MvPolynomial.map φ (Q m)))‖ ≤
        (2:ℝ)^(-40*(P+(A+C₀*((J:ℝ)+q.totalDegree))/40)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂Hom (C.comp φ) x q) -
      coeff d (MvPolynomial.eval₂Hom (C.comp φ) y (entry77Recombine q Q))‖ ≤ (2:ℝ)^(-40*P) := by
  refine entry77Recombine_tail q Q (C.comp φ) x y hfix J P (A+C₀*((J:ℝ)+q.totalDegree))
    (by positivity) (fun m hm => entry77FixedBudget q φ (entry77FixedPoint x) J A C₀ hc hm (hq m hm) hx) ?_ d hd
  have eq (z : Fin 2 × Fin 3 → MvPowerSeries σ K) (f : MvPolynomial (Fin 2 × Fin 3) F) :
      MvPolynomial.eval₂Hom (C.comp φ) z f = MvPolynomial.aeval z (MvPolynomial.map φ f) := by
    have eq' : MvPolynomial.eval₂Hom (C.comp φ) z =
        (MvPolynomial.aeval z).toRingHom.comp (MvPolynomial.map φ) := by
      ext i <;> simp
      rfl
    exact DFunLike.congr_fun eq' f
  intro m hm j hj
  rw [eq,eq]
  exact he m hm j hj
#print axioms entry77RecombineBound
end Q484.Katz
