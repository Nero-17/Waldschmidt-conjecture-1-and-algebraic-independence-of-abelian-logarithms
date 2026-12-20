import Q484.SignedDirection.Projective
import Q484.SignedDirection.Pair
namespace Q484.Signed
open Module
open scoped Matrix Classical
variable {L E W κ ν : Type*} [Field L] [CharZero L]
    [AddCommGroup W] [Module L W] [AddCommGroup E] [Module ℚ E]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    (ω η : W) (pair : W →ₗ[L] W →ₗ[L] L)
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {U V : Submodule ℚ E} (c : Basis κ ℚ U) (c' : Basis ν ℚ V)

/-- AC II §2.3, evaluated on the two complementary differentials. -/
def rawPR {U : Submodule ℚ E} (c : Basis κ ℚ U) (reg : W) (m : L) : Prop :=
  ∀ z : L, z = 0 ∨ z = 1 → pair reg (η + z • ω) =
    ((-2 : L) • ((Matrix.of fun i j => T (c i) (c j)) +
      z • Matrix.vecMulVec (fun i => Q (c i)) (fun i => Q (c i)))).det / m^2 /
        pair ω (η + z • ω) ^ (Fintype.card κ - 1)

variable (hs : ∀ x y, T x y = T y x)
    (e : W ≃ₗ[L] (Fin 2 → L)) (hω : e ω = ![1,0]) (hη : e η = ![0,1])
    (d : L) (hd : d ≠ 0) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)

include hs hω hη hd pω pη pωη pηω in
theorem rawPR_coordinates (hu : U ≠ ⊥) (x : W) (m : L) (hm : m ≠ 0)
    (hr : rawPR Q T ω η pair c x m) :
    ∃ t : L, t ≠ 0 ∧ signedCoordinates e x = t • basisPR Q T c := by
  let H : Sym2 κ → L := Sym2.lift ⟨fun i j => T (c i) (c j),fun _ _ => hs _ _⟩
  exact rawPair_direction Q T c hu (fun i => Q (c i)) H (fun _ => rfl)
    (fun _ _ => rfl) d m hd hm ω η x e hω hη pair pω pη pωη pηω hr

variable [FiniteDimensional ℚ E] (b : Basis (Fin (finrank ℚ E)) ℚ E)
    (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))

include hi hω hη hd pω pη pωη pηω in
theorem rawPR_injective (hu : U ≠ ⊥) (hv : V ≠ ⊥)
    (x y : W) (m n : L) (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : rawPR Q T ω η pair c x m) (hr' : rawPR Q T ω η pair c' y n) :
    x ≠ 0 ∧ y ≠ 0 ∧ ((∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V) := by
  have hx := rawPR_coordinates Q T ω η pair c hs e hω hη d hd pω pη pωη pηω hu x m hm hr
  have hy := rawPR_coordinates Q T ω η pair c' hs e hω hη d hd pω pη pωη pηω hv y n hn hr'
  exact ⟨actual_regulator_ne Q T hs b hi c e hu x hx,
    actual_regulator_ne Q T hs b hi c' e hv y hy,
    actual_regulator_iff Q T hs b hi c c' e x y hx hy⟩

#print axioms rawPR_injective
end Q484.Signed
