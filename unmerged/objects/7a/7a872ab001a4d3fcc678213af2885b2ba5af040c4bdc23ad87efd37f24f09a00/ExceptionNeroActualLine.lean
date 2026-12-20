import Q484.Crystal.ExceptionLineChange
import Q484.Crystal.ExceptionNormalizeRest
import Q484.Crystal.ExceptionNeroNoException

namespace Q484.Crystal
open Q484.JointCrystal

/-- Transfer the actual Hodge line using the same endomorphisms on both
bases. There is no transcendence-degree assumption. -/
theorem exceptionNeroActualLine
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
      cmHodgeLine k X := by
  let N := fun d => LinearMap.toMatrix deRham deRham (u d)
  have hX : ∀ d, X * N d = g d * X := fun d => (inter d).symm
  have spanN := exceptionNormalizeSpan g N X spanG detX hX
  obtain ⟨hd,ha,he⟩ := exceptionNeroBettiBasis k deRham betti u coeff action
  exact exceptionLineChange k N (fun d => LinearMap.toMatrix betti betti (u d)) g spanN
    (LinearMap.toMatrix deRham betti (LinearMap.id : V →ₗ[K] V)) X hd
    (by rw [detX]; exact one_ne_zero) ha alg he hX

#print axioms exceptionNeroActualLine
end Q484.Crystal
