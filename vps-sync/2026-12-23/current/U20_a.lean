import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry

namespace Q484.TenBridge
open Q484.Geometry Q484.Rank Q484.Curve
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

theorem u20a_presentation [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) (sc : cubicScalings E c)
    (dim : Module.finrank ℚ (lieSpace E.variety E.origin) = 1) :
    ∃ P : CubicPresentation, P.E = E := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one dim
  let t := e.symm
  let f : lieSpace E.variety E.origin →ₗ[ℚ] ℚ × ℚ :=
    t.toLinearMap.prod 0
  have inj : Function.Injective f := by
    intro v w h
    exact t.injective (congrArg Prod.fst h)
  refine ⟨⟨E, c, sc, f, inj, ?_⟩, rfl⟩
  intro a b
  have nil (z : ℚ) : (TrivSqZeroExt.inr z : DualNumber ℚ)^2 = 0 := by
    rw [sq]
    exact TrivSqZeroExt.inr_mul_inr (R := ℚ) z z
  rw [pow_succ, nil, nil, zero_mul, mul_zero, sub_zero]
  constructor
  · rintro ⟨v, hv⟩
    have hb : (0 : ℚ) = b := congrArg Prod.snd hv
    subst b
    rfl
  · intro h
    have hb : b = 0 := congrArg TrivSqZeroExt.snd h
    exact ⟨t.symm a, Prod.ext (t.apply_symm_apply a) hb.symm⟩

theorem u20a_twisted_point [DecidableEq Ω] (nl : ShortNagellLutz) :
    ∃ (r : Ω) (hr : r ^ 2 = 5),
      let x := counterTwist r hr counterP
      let J := ellipticCM algebraicI algebraicI_sq
      (∀ n : ℤ, n • x = 0 → n = 0) ∧ J (J x) = -x ∧
      ∀ a b : ℤ, a • x + b • J x = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Ω) (by decide : 0 < 2)
  have hinf := counterTwist_infinite r hr (nagellLutz_specialize nl)
  have hs := ellipticCM_square algebraicI algebraicI_sq (counterTwist r hr counterP)
  exact ⟨r, hr, hinf, hs, counter_point_independence _ _ hs hinf⟩

end
end Q484.TenBridge
