import Q484.Height.ComplexEmbedding
import Q484.Height.ComplexTorsion
import Q484.Height.PeriodQuotient

namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem schemePeriodBasis {K F H : Type} [Field K] [Field F] [Algebra K F]
    [DecidableEq F] [Algebra F ℂ] [AddCommGroup H] {N : ℕ} [NeZero N]
    (W : WeierstrassCurve.Affine K)
    (φ : H →+ Point (W.baseChange F)) (hφ : Function.Injective φ)
    (uni : ℂ →+ Point ((W.baseChange F).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective uni) (exactness : ∀ w, uni w = 0 ↔ ∃ a, Λ a = w)
    (inj : Function.Injective Λ)
    (β₀ : killedBy N H ≃+ ZMod N × ZMod N) :
    ∃ β : killedBy N H ≃+ ZMod N × ZMod N, ∀ v : ℤ × ℤ, complexPointEmbedding W F
      (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = uni (Λ v / (N:ℂ)) := by
  have hn := NeZero.ne N
  let b := periodBasis uni Λ surj inj exactness N hn
  let m := (complexPointEmbedding W F).comp φ
  have hm : Function.Injective m := (complexPointEmbedding_injective W F).comp hφ
  have ha := complexTorsion_card_of_basis N β₀ hn
  have hc := complexTorsion_card_of_basis N b hn
  let e := complexTorsionEquiv N hn m hm ha hc
  refine ⟨e.trans b,fun v => ?_⟩
  have hv : b (periodProjection uni Λ exactness N hn v) = ((v.1 : ZMod N),(v.2 : ZMod N)) :=
    bettiBasis_apply _ _ _ _ _
  change m (e.symm (b.symm ((v.1 : ZMod N),(v.2 : ZMod N)))).val = _
  rw [← hv,AddEquiv.symm_apply_apply]
  refine (complexTorsionEquiv_symm N hn m hm ha hc _).trans ?_
  change uni ((N : ℚ)⁻¹ • Λ v) = _
  rw [Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul]

#print axioms schemePeriodBasis
end Q484.Height
