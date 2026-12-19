import Q484.SignedDirection.Polarization

namespace Q484.HeightFull
open Q484.Signed Module
open scoped Matrix

/-- Ordinary coordinates (without the sign reversal in signedCoordinates).
The pencil is written as r false - z * r true. -/
theorem n7BasisPRCoordinates {L E W I : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [AddCommGroup W] [Module L W]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    {U : Submodule ℚ E} (c : Basis I ℚ U)
    (ω η reg : W) (e : W ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1,0]) (hη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (d m : L) (hd : d ≠ 0)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    (hp : regulatorPairing Q T ω η pair c reg m)
    (r : Bool → L)
    (pencil : ∀ z : L, z = 0 ∨ z = 1 → r false - z * r true =
      ((Matrix.of fun i j => T (c i) (c j)) +
        z • Matrix.vecMulVec (fun i => Q (c i)) (fun i => Q (c i))).det) :
    e reg 0 = ((-2/d) ^ Fintype.card I / m^2) * r false ∧
    e reg 1 = ((-2/d) ^ Fintype.card I / m^2) * r true := by
  let H : Sym2 I → L := Sym2.lift ⟨fun i j => T (c i) (c j), fun _ _ => hs _ _⟩
  have raw := regulatorPairing.raw Q T ω η pair hs c reg m hp
  have hr : reg = e reg 0 • ω + e reg 1 •
      (algebraMap L L 0 • ω + algebraMap L L 1 • η) := by
    apply e.injective
    simp only [map_zero, map_one, zero_smul, zero_add, one_smul, map_add, map_smul, hω, hη]
    funext i
    fin_cases i <;> simp
  have atPoint (z : L) (hz : z = 0 ∨ z = 1) :
      e reg 0 - z * e reg 1 =
        ((-2/d) ^ Fintype.card I / m^2) * (r false - z * r true) := by
    have eq := rawRegulatorPair (fun i => Q (c i)) H 0 1 d z hd m (e reg 0) (e reg 1)
      ω η reg pair pω pη pωη pηω hr (raw z hz)
    change e reg 0 + e reg 1 * (0 - 1 * z) =
      ((-2/d) • ((Matrix.of fun i j => T (c i) (c j)) +
        z • Matrix.vecMulVec (fun i => Q (c i)) (fun i => Q (c i)))).det / m^2 at eq
    rw [Matrix.det_smul, ← pencil z hz] at eq
    linear_combination eq
  have h0 := atPoint 0 (Or.inl rfl)
  have h1 := atPoint 1 (Or.inr rfl)
  simp only [zero_mul, sub_zero] at h0
  refine ⟨h0, ?_⟩
  linear_combination h0 - h1

#print axioms n7BasisPRCoordinates
end Q484.HeightFull
