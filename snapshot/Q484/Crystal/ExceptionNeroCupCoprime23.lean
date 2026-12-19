import Q484.Crystal.ExceptionNeroCupN7Split
import Q484.Crystal.PDInfinityCover
import Q484.Crystal.TraceTransportInfinityBase
import Q484.Crystal.ExceptionDeuringRealInfOriginN7

namespace Q484.Crystal.NeroFirstCopy
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)

theorem cupInfinityCoprime23 (B : pdInfinityRing W) (cop : IsCoprime (traceFrobZ W) B) :
    IsCoprime (traceFrobZ W) (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W)) := by
  have eq : pdInfinityEq W (traceFrobT W) (traceFrobZ W) = 0 :=
    trace_infinity_image W (AlgHom.id R (pdInfinityRing W))
  obtain ⟨a,b,h⟩ := cop
  obtain ⟨c,d,k⟩ := pdInfinity_cover W _ _ eq
  refine ⟨a + b * B * c,b * d,?_⟩
  calc
    _ = a * traceFrobZ W + b * B * (c * traceFrobZ W +
        d * pdInfinityFz W (traceFrobT W) (traceFrobZ W)) := by ring
    _ = 1 := by rw [k,mul_one,h]

theorem cupInfinitySplit23 (B : pdInfinityRing W) (cop : IsCoprime (traceFrobZ W) B)
    {T V S : Type u} [CommRing T] [CommRing V] [CommRing S]
    [Algebra R T] [Algebra R V] [Algebra R S]
    [Algebra (pdInfinityRing W) T] [Algebra (pdInfinityRing W) V]
    [Algebra (pdInfinityRing W) S] [Algebra T S] [Algebra V S]
    [IsScalarTower R (pdInfinityRing W) T] [IsScalarTower R T S] [IsScalarTower R V S]
    [IsScalarTower (pdInfinityRing W) T S] [IsScalarTower (pdInfinityRing W) V S]
    [IsLocalization.Away (traceFrobZ W) T]
    [IsLocalization.Away (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W)) V]
    [IsLocalization.Away (traceFrobZ W * (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W))) S]
    (res : T →ₗ[R] R) (vanish : ∀ x, res (algebraMap (pdInfinityRing W) T x) = 0)
    (δ : Derivation R S S) (δT : Derivation R T T) (δV : Derivation R V V)
    (hi : ∀ x, δ (algebraMap T S x) = algebraMap T S (δT x))
    (hj : ∀ v, δ (algebraMap V S v) = algebraMap V S (δV v))
    (ex : ∀ x, res (δT x) = 0) :
    ∃ F : S →ₗ[R] R, (∀ x, F (algebraMap T S x) = res x) ∧
      (∀ v, F (algebraMap V S v) = 0) ∧ (∀ z, F (δ z) = 0) ∧
      ∀ G : S →ₗ[R] R, (∀ x, G (algebraMap T S x) = res x) →
        (∀ v, G (algebraMap V S v) = 0) → G = F :=
  cupN7_split _ _ (cupInfinityCoprime23 W B cop) res vanish δ δT δV hi hj ex

#print axioms cupInfinityCoprime23
#print axioms cupInfinitySplit23
end Q484.Crystal.NeroFirstCopy
