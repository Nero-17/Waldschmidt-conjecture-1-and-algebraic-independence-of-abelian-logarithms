import JActual39LeftInverse
import JActual39KernelRanks
namespace Q484.Main

theorem actual39_kernel_recovery {n m r : ℕ}
    (E : Matrix (Fin r) (Fin n × Fin m) ℚ)
    {K : Type} [Field K] [CharZero K]
    (c : Fin (Module.finrank ℚ (LinearMap.ker E.mulVecLin)) → K)
    (y : Fin n × Fin m → K)
    (hy : ∀ z, y z = ∑ i, actual39_kernel_family E i z.1 z.2 • c i) :
    Submodule.span ℚ (Set.range c) = Submodule.span ℚ (Set.range y) :=
  Q484.Rank.actual39_basis_recovery (LinearMap.ker E.mulVecLin)
    (Module.finBasis ℚ (LinearMap.ker E.mulVecLin)) c y hy
end Q484.Main
