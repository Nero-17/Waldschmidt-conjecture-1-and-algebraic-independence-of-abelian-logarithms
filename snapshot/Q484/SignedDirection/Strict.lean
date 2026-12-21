import Q484.SignedFull.Strict
import Q484.SignedFull.FiniteForward

namespace Q484.Signed
open Matrix

theorem strictAC_factor {L W ι δ R Sha : Type*}
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype δ] [DecidableEq δ]
    [CommRing R] [Nonempty Sha]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent ℚ (Sum.elim q H))
    (d : L) (hd : d ≠ 0) (C₀ : Matrix ι δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (φ : R →+* L) (V : Fin 2 → PowerSeries L) (F : Module.End L W)
    (reg : W) (coord : W ≃ₗ[L] (Fin 2 → L))
    (c tors : ℕ) (logarithm : L) (hc : 0 < c) (htors : 0 < tors)
    (hlog : logarithm ≠ 0) (fin : Finite Sha)
    (ac : Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 →
      ∃ u : Rˣ, signedRowCoeff (Fintype.card ι) V =
        coord ((φ (u : R) * bsdScalar Sha c tors logarithm (Fintype.card ι)) •
          (((1-F)^2 : Module.End L W) reg))) :
    ∃ factor : L, factor ≠ 0 ∧ signedRowCoeff (Fintype.card ι) V =
      factor • coord (((1-F)^2 : Module.End L W) reg) := by
  have hs := strictAC q H hi (-2/d) (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd)
    0 C₀ hinj hker
  simp only [zero_smul, add_zero] at hs
  obtain ⟨u, hu⟩ := ac fin hs
  have hb : bsdScalar Sha c tors logarithm (Fintype.card ι) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr hc.ne'))
      (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr htors.ne')) (pow_ne_zero _ hlog))
  rw [map_smul] at hu
  exact ⟨_, mul_ne_zero (u.isUnit.map φ).ne_zero hb, hu⟩

#print axioms strictAC_factor
end Q484.Signed
