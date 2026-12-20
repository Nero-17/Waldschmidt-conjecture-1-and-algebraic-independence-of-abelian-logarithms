import Q484.SignedDirection.Polarization
import Q484.SignedDirection.Projective

namespace Q484.Signed
open Module
open scoped Matrix Classical

theorem direction_pairing {E L W κ ν : Type} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup W] [Module L W]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))
    (ω η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (d : L) (hd : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    {U V : Submodule ℚ E} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)
    (hu : U ≠ ⊥) (hv : V ≠ ⊥) (x y : W) (m n : L) (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : regulatorPairing Q T ω η pair c x m) (hr' : regulatorPairing Q T ω η pair c' y n) :
    x ≠ 0 ∧ y ≠ 0 ∧ ((∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V) := by
  exact rawPR_injective Q T ω η pair c c' hs e heω heη d hd pω pη pωη pηω b hi
    hu hv x y m n hm hn (regulatorPairing.raw Q T ω η pair hs c x m hr)
    (regulatorPairing.raw Q T ω η pair hs c' y n hr')

#print axioms direction_pairing
end Q484.Signed
