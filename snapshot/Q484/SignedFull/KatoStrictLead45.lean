import Q484.SignedOrders.StrictKernel
import Q484.SignedDirection.Strict
import Q484.SignedFull.KatoACPairSign43

namespace Q484.Signed
open Matrix

theorem katoStrictLead45 {K L W ι R Sha : Type*}
    [Field K] [Field L] [CharZero L] [Algebra K L]
    [AddCommGroup W] [Module L W]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommRing R] [Nonempty Sha]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (d : L) (hd : d ≠ 0) (φ : R →+* L) (series : ℕ → W)
    (F : Module.End L W) (reg : W)
    (c tors : ℕ) (logarithm : L) (hc : 0 < c) (htors : 0 < tors)
    (hlog : logarithm ≠ 0) (fin : Finite Sha)
    (ac : ∀ (n : ℕ) (C : Matrix ι (Fin n) L), Function.Injective C.mulVec →
      (∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C *ᵥ y = x) → Finite Sha →
      (Cᵀ * ((-2/d) • (Matrix.of fun i j => H s(i,j))) * C).det ≠ 0 →
      ∃ u : Rˣ, series (Fintype.card ι) =
        (φ (u : R) * bsdScalar Sha c tors logarithm (Fintype.card ι)) •
          (((1-F)^2 : Module.End L W) reg)) :
    ∃ s : L, s ≠ 0 ∧ series (Fintype.card ι) =
      s • (((1-F)^2 : Module.End L W) reg) := by
  obtain ⟨n,C,hinj,hker,hdet⟩ := strictKernelAC q H hi (-2/d)
    (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd)
  obtain ⟨u,hu⟩ := ac n C hinj hker fin hdet
  have hb : bsdScalar Sha c tors logarithm (Fintype.card ι) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr hc.ne'))
      (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr htors.ne')) (pow_ne_zero _ hlog))
  exact ⟨_, mul_ne_zero (u.isUnit.map φ).ne_zero hb, hu⟩

#print axioms katoStrictLead45
end Q484.Signed
