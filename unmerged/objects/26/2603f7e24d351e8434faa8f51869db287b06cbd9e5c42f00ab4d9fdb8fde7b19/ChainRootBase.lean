import Q484.SingleCrystal.ChainRootSigmaInput
import Q484.SingleCrystal.ChainDoubleInitial
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedUnit Q484.Height.MarkedProjection Q484.Crystal
open scoped Classical
set_option maxHeartbeats 900000
variable {K F H B R T : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ] [Algebra F ℂ]
  [IsScalarTower K F ℂ] [AddCommGroup H] [AddCommGroup B] [AddCommGroup R] [AddCommGroup T]

theorem chainRootBase (pr₀ : R →+ H) (κ₀ : pr₀.ker ≃+ Additive Kˣ)
    (s₀ : H → R) (hs₀ : ∀ a, pr₀ (s₀ a) = a)
    (pr : T →+ B) (κ : pr.ker ≃+ Additive Fˣ)
    (s : B → T) (hs : ∀ a, pr (s a) = a)
    (e : H →+ B) (tr : R →+ T) (x : R) (y : T)
    (tx : tr x = y) (tp : ∀ a, e (pr₀ a) = pr (tr a))
    (tk : ∀ v : Kˣ, tr (κ₀.symm (Additive.ofMul v)).val =
      (κ.symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom v))).val)
    (ts : tr (s₀ (pr₀ x)) = s (e (pr₀ x)))
    (S : ℂ → ℂ) (z q c : ℂ)
    (base : algebraMap K ℂ (markedCoordinate pr₀ κ₀ s₀ hs₀ x : K) * sigmaInverse S z q = Complex.exp c) :
    algebraMap F ℂ (markedCoordinate pr κ s hs y : F) * sigmaInverse S z q = Complex.exp c := by
  rw [← tx, markedCoordinate_baseChange pr₀ κ₀ s₀ hs₀ pr κ s hs (algebraMap K F) e tr tk x (tp x) ts]
  change algebraMap F ℂ (algebraMap K F (markedCoordinate pr₀ κ₀ s₀ hs₀ x : K)) * _ = _
  rw [← IsScalarTower.algebraMap_apply K F ℂ]
  exact base
#print axioms chainRootBase
end Q484.JointCrystal
