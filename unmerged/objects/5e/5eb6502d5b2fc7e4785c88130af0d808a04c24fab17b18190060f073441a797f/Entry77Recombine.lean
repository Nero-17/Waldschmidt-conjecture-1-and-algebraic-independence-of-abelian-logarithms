import Q484.Katz.Entry77SplitProduct
namespace Q484.Katz
open MvPolynomial
noncomputable section
variable {F R : Type} [CommRing F] [CommRing R]
def entry77Recombine (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F) : MvPolynomial Entry77Vars F :=
  ∑ m ∈ q.support, rename (entry77SplitEquiv ∘ Sum.inl) (entry77Fixed q m) *
    rename (entry77SplitEquiv ∘ Sum.inr) (Q m)
theorem entry77Recombine_eval (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    (φ : F →+* R) (x : Entry77Vars → R) :
    eval₂Hom φ x (entry77Recombine q Q) = ∑ m ∈ q.support,
      eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m) *
      eval₂Hom φ (entry77MovingPoint x) (Q m) := by
  simp only [entry77Recombine,map_sum,map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eval₂Hom_rename]
  rfl

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 650000
theorem entry77Recombine_tail {K σ : Type} [NormedField K] [IsUltrametricDist K]
    (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    (φ : F →+* MvPowerSeries σ K) (x y : Entry77Vars → MvPowerSeries σ K)
    (hfix : entry77FixedPoint x = entry77FixedPoint y)
    (J : ℕ) (P R : ℝ) (hr : 0 ≤ R)
    (ha : ∀ m ∈ q.support, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖MvPowerSeries.coeff d (eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m))‖ ≤ (2:ℝ)^R)
    (he : ∀ m ∈ q.support, ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖MvPowerSeries.coeff d (eval₂Hom φ (entry77MovingPoint x) (entry77Moving (F:=F) m)) -
        MvPowerSeries.coeff d (eval₂Hom φ (entry77MovingPoint y) (Q m))‖ ≤ (2:ℝ)^(-40*(P+R/40)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖MvPowerSeries.coeff d (eval₂Hom φ x q) -
      MvPowerSeries.coeff d (eval₂Hom φ y (entry77Recombine q Q))‖ ≤ (2:ℝ)^(-40*P) := by
  rw [entry77Recombine_eval q Q φ y,← hfix]
  have main := entry77SplitProduct (σ:=σ) (K:=K) (F:=F) q φ x (entry77MovingPoint y) Q J P R hr ha he d hd
  exact main

#print axioms entry77Recombine_tail
end
end Q484.Katz
