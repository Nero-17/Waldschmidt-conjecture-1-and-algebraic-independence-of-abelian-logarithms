import Q484.Crystal.ExceptionNeroActualLine

namespace Q484.Crystal
open Q484.JointCrystal

theorem exceptionHodgeN6 (k : Type) [Field k] {K : Type} [Field K] [Algebra k K]
    (X : Matrix (Fin 2) (Fin 2) K) (hd : X.det ≠ 0) :
    cmHodgeLine k X ↔
      ((X 0 0 ≠ 0 ∧ X 1 0 / X 0 0 ∈ Set.range (algebraMap k K)) ∨
       (X 0 0 = 0 ∧ X 1 0 ≠ 0 ∧ X 0 0 / X 1 0 ∈ Set.range (algebraMap k K))) := by
  constructor
  · rintro ⟨c,a,hc,h⟩
    by_cases hz : X 0 0 = 0
    · have hn : X 1 0 ≠ 0 := by
        intro he
        exact hd (by simp [Matrix.det_fin_two, hz, he])
      exact Or.inr ⟨hz,hn,0,by simp [hz]⟩
    · left
      refine ⟨hz,a 1 / a 0,?_⟩
      rw [map_div₀, h 1, h 0, mul_div_mul_left _ _ hc]
  · rintro (⟨hn,t,ht⟩ | ⟨hz,hn,_⟩)
    · refine ⟨X 0 0, ![1,t],hn,?_⟩
      intro i
      fin_cases i
      · simp
      · change X 1 0 = X 0 0 * algebraMap k K t
        rw [ht,mul_div_cancel₀ _ hn]
    · refine ⟨X 1 0, ![0,1],hn,?_⟩
      intro i
      fin_cases i <;> simp [hz]

#print axioms exceptionHodgeN6

theorem exceptionBettiHodgeN6
    (k : Type) [Field k] [CharZero k]
    {K κ V : Type} [Field K] [CharZero K] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    [AddCommGroup V] [Module K V]
    (deRham betti : Module.Basis (Fin 2) K V) (u : κ → Module.End K V)
    (coeff : κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ d j, u d (betti j) =
      ∑ a, algebraMap k K (coeff d a j) • betti a)
    (g : κ → Matrix (Fin 2) (Fin 2) K)
    (spanG : Submodule.span K (Set.range g) = ⊤)
    (alg : ∀ d a b, g d a b ∈ Set.range (algebraMap k K))
    (X : Matrix (Fin 2) (Fin 2) K) (detX : X.det = 1)
    (inter : ∀ d, g d * X = X * LinearMap.toMatrix deRham deRham (u d)) :
    cmHodgeLine k (LinearMap.toMatrix deRham betti (LinearMap.id : V →ₗ[K] V)) ↔
      ((X 0 0 ≠ 0 ∧ X 1 0 / X 0 0 ∈ Set.range (algebraMap k K)) ∨
       (X 0 0 = 0 ∧ X 1 0 ≠ 0 ∧ X 0 0 / X 1 0 ∈ Set.range (algebraMap k K))) := by
  exact (exceptionNeroActualLine k deRham betti u coeff action g spanG alg X detX inter).trans
    (exceptionHodgeN6 k X (by rw [detX]; exact one_ne_zero))

#print axioms exceptionBettiHodgeN6
end Q484.Crystal
