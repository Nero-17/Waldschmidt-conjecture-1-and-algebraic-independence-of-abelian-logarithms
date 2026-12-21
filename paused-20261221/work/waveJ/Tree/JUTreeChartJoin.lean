import JUTreeChart
import JTTreeKernel

namespace Q484.Curve

theorem lattice_chart_branch {k R S C W Y Z ι : Type*}
    [Field k] [IsAlgClosed k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Field C] [Algebra k C]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [AddCommGroup Z]
    (φ : R →ₐ[k] S) (o : R →ₐ[k] k)
    [Module.Finite k (S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom))]
    (expMap : W →+ Z) (basis : Module.Basis ι ℤ expMap.ker) (i : ι)
    (chart : (S →ₐ[k] k) → Y) (hinj : Function.Injective chart)
    (heq : ∀ f : S →ₐ[k] k, f.comp φ = (Algebra.ofId k k).comp o ↔
      (2 : ℕ) • chart f = 0)
    (hcover : ∀ y : Y, (2 : ℕ) • y = 0 → ∃ f, chart f = y)
    (complexChart : (S →ₐ[k] C) → Z) (cinj : Function.Injective complexChart)
    (ceq : ∀ f : S →ₐ[k] C, f.comp φ = (Algebra.ofId k C).comp o ↔
      (2 : ℕ) • complexChart f = 0)
    (ccover : ∀ z : Z, (2 : ℕ) • z = 0 → ∃ f, complexChart f = z) :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  lattice_geometric_branch expMap basis i
    (two_kernel_chart φ o chart hinj heq hcover)
    (two_kernel_chart φ o complexChart cinj ceq ccover)

end Q484.Curve
