import JUTreeChart
import JUTreeFinite
import JTTreeKernel

namespace Q484.Curve

theorem geometric_two_from_finite_chart
    {k R S C W Y Z : Type*} [Field k] [IsAlgClosed k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [Module.Finite R S]
    [Field C] [Algebra k C] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Y] [AddCommGroup Z]
    (φ : R →ₐ[k] S) (o : R →ₐ[k] k) (hφ : ∀ r, algebraMap R S r = φ r)
    (p : (S →ₐ[k] k) → Y) (pc : (S →ₐ[k] C) → Z)
    (hp : Function.Injective p) (hpc : Function.Injective pc)
    (eqk : ∀ f : S →ₐ[k] k, f.comp φ = (Algebra.ofId k k).comp o ↔ (2 : ℕ) • p f = 0)
    (eqc : ∀ f : S →ₐ[k] C, f.comp φ = (Algebra.ofId k C).comp o ↔ (2 : ℕ) • pc f = 0)
    (cov : ∀ x : Y, (2 : ℕ) • x = 0 → ∃ f, p f = x)
    (covc : ∀ x : Z, (2 : ℕ) • x = 0 → ∃ f, pc f = x)
    (expMap : W →+ Z) [Module.Free ℤ expMap.ker] [Nontrivial expMap.ker] :
    ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0 := by
  classical
  letI := treeFiberFinite φ o hφ
  let basis := Module.Free.chooseBasis ℤ expMap.ker
  obtain ⟨x, hx⟩ := exists_ne (0 : expMap.ker)
  have hi : Nonempty (Module.Free.ChooseBasisIndex ℤ expMap.ker) := by
    by_contra h
    apply hx
    apply basis.repr.injective
    ext i
    exact (h ⟨i⟩).elim
  exact lattice_geometric_branch expMap basis (Classical.choice hi)
    (two_kernel_chart φ o p hp eqk cov) (two_kernel_chart φ o pc hpc eqc covc)
end Q484.Curve
