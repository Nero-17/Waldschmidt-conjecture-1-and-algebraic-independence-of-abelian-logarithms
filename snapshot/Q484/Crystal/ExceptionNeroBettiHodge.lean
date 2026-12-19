import Q484.Crystal.ExceptionNeroNoException

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal

/-- The de Rham vector indexed by zero generates the Hodge line. Its
Betti coordinates form column zero. The action coefficients are the
Betti structure input from André I §5.3.3. -/
theorem exceptionNeroBettiHodge
    (k : Type) [Field k] [CharZero k]
    {K α κ : Type} [Field K] [CharZero K] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (deRham betti : ∀ i, Module.Basis (Fin 2) K (V i))
    (u : ∀ i, κ → Module.End K (V i))
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, u i d (betti i j) =
      ∑ a, algebraMap k K (coeff i d a j) • betti i a)
    (lower : ∀ i : α, (3 : Cardinal) ≤ Algebra.trdeg k
      (periodField k (endoEntries (fun j d =>
        LinearMap.toMatrix (deRham j) (deRham j) (u j d))) {i})) :
    ∀ i, ¬ cmHodgeLine k (LinearMap.toMatrix (deRham i) (betti i)
      (LinearMap.id : V i →ₗ[K] V i)) := by
  intro i
  obtain ⟨hd, ha, he⟩ := exceptionNeroBettiBasis k (deRham i) (betti i)
    (u i) (coeff i) (action i)
  exact exceptionNeroNoException k
    (fun j d => LinearMap.toMatrix (deRham j) (deRham j) (u j d)) lower i
    (LinearMap.toMatrix (deRham i) (betti i) (LinearMap.id : V i →ₗ[K] V i))
    (fun d => LinearMap.toMatrix (betti i) (betti i) (u i d)) hd ha he

#print axioms exceptionNeroBettiHodge
end Q484.Crystal
