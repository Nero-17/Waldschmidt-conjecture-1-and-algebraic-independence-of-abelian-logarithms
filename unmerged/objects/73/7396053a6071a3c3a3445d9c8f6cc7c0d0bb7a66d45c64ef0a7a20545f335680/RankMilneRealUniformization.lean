import Q484.HeightFull.RankMilneConjField
import Q484.HeightFull.RankMilneConjFix
import Q484.Crystal.GraphExtension

namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Filter
open scoped Classical

/-- Real uniformization and the scalar lift of an algebraic endomorphism on a
short Weierstrass curve. The point map is specified by its rational graph. -/
def RankMilneRealUniformization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (τ : K →+* ℂ) (σ : K ≃+* K) (_ : ∀ x, τ (σ x) = star (τ x))
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (_ : (E.map σ.toRingHom).toAffine = E)
    (c : AddMonoid.End E.Point) (_ : Function.Injective c)
    (_ : ∀ y, markedX (c y) = σ (markedX y))
    (_ : ∀ y, markedY (c y) = σ (markedY y)),
    let ι := abscissaPoint E τ
    ∃ (π : ℂ →+ (E.map τ).toAffine.Point) (Λ : ℤ × ℤ →+ ℂ),
      Function.Surjective π ∧
      (∀ z, π z = 0 ↔ ∃ k, Λ k = z) ∧
      (∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1)) ∧
      (∀ z x, π z = ι x → π (star z) = ι (c x)) ∧
      ∀ (f : AddMonoid.End E.Point) (P Q : Bool → MvPolynomial Bool K),
        (∀ᶠ x in cofinite, onGraph E P Q x (f x)) →
        ∃ a : ℂ, ∀ z x, π z = ι x → π (a*z) = ι (f x)

end Q484.HeightFull
