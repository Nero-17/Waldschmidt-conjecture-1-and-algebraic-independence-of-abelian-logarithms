import Q484.OneEquation.OrdinaryTargets
import Q484.Perimeter.UniformSteiner

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
noncomputable section

def positiveScaleTarget25 (T : ImageTarget) (a : ℝ) : ImageTarget where
  Y := T.Y
  dist x y := a * T.dist x y
  cost S _ x D _ V := a * T.cost S x D V

theorem positiveScale_mem25 {T : ImageTarget} (h : T ∈ ordinaryTargets)
    {a : ℝ} (ha : 0 < a) : positiveScaleTarget25 T a ∈ ordinaryTargets := by
  obtain ⟨ord,ext⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun x y => mul_nonneg ha.le (ord.nonneg x y)
  · intro x
    exact (congrArg (a * ·) (ord.self x)).trans (mul_zero a)
  · intro S _ x D _
    exact (congrArg (a * ·) (ord.zero S x D)).trans (mul_zero a)
  · intro S _ y D _ V hv
    exact (congrArg (a * ·) (ord.collapse S y D V hv)).trans (mul_zero a)
  · intro S _ x y D _ V hv
    have ht := mul_le_mul_of_nonneg_left (ord.transport S x y D V hv) ha.le
    simpa only [positiveScaleTarget25, mul_add, Finset.mul_sum, mul_assoc] using ht
  · intro S _ _ x
    obtain ⟨Q,t,ht,hval,hpl⟩ := ord.normal S x
    refine ⟨Q,a*t,mul_nonneg ha.le ht,?_,?_⟩
    · intro D _ V hv
      exact (congrArg (a * ·) (hval D V hv)).trans (mul_assoc a t _).symm
    · intro I _ e D _ V hv
      exact (congrArg (a * ·) (hpl I e D V hv)).trans (mul_assoc a t _).symm
  · intro r x i j hij
    exact congrArg (a * ·) (ord.wire x i j hij)
  · intro S _ x y short
    exact ext.extension S x a ha y short

theorem ordinary_bound_scaled25 {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℝ) (M : ℝ)
    (bound : ∀ T ∈ ordinaryTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  intro T hT a ha y short
  exact bound _ (positiveScale_mem25 hT ha) y short

#print axioms ordinary_bound_scaled25
end
end Q484.Crystal.NeroFirstCopy
