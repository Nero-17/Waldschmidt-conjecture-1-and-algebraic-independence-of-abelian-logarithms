import Q484.SignedFull.KatoRegCross40

namespace Q484.Signed

theorem katoACPairSign43 {L W : Type} [Field L] [AddCommGroup W] [Module L W]
    (p : ℕ) (ap : ℤ) (hp : (p : L) ≠ 0)
    (F : Module.End L W) (coord : W ≃ₗ[L] (Fin 2 → L))
    (ω : W) (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (series : ℕ → W) (m : ℕ) (reg : W) (s : L)
    (ac : series m = s • (((1-F)^2 : Module.End L W) reg))
    (ρ : Fin 2 → L)
    (he : ∀ j, (ap : L) * ρ j - (p : L) * ρ j ^ 2 = 1) :
    ∀ j, coord (series m) 0 + ρ j * coord (series m) 1 =
      s * ((1 - ρ j) ^ 2 * (coord reg 0 + ρ j * coord reg 1)) := by
  intro j
  have eig (v : W) : coord (F v) 0 + ρ j * coord (F v) 1 =
      ρ j * (coord v 0 + ρ j * coord v 1) := by
    have hv : v = coord v 0 • ω + coord v 1 • F ω := by
      apply coord.injective
      rw [map_add, map_smul, map_smul, hω, hF]
      ext i
      fin_cases i <;> simp
    have hf : F v = coord v 0 • F ω + coord v 1 • F (F ω) := by
      exact (congrArg F hv).trans (by rw [map_add, map_smul, map_smul])
    rw [hf, hrel]
    have root : (ap : L) / (p : L) * ρ j - 1 / (p : L) = ρ j ^ 2 := by
      rw [div_mul_eq_mul_div, ← sub_div, div_eq_iff hp]
      linear_combination he j
    simp [hω, hF, -one_div]
    linear_combination (coord v 1) * root
  have step (v : W) : coord ((1-F : Module.End L W) v) 0 +
      ρ j * coord ((1-F : Module.End L W) v) 1 =
      (1 - ρ j) * (coord v 0 + ρ j * coord v 1) := by
    change coord (v - F v) 0 + ρ j * coord (v - F v) 1 = _
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    linear_combination -eig v
  rw [ac, pow_two, Module.End.mul_apply, map_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc (ρ j) s, mul_comm (ρ j) s,
    mul_assoc s, ← mul_add, step, step]
  ring

#print axioms katoACPairSign43
end Q484.Signed
