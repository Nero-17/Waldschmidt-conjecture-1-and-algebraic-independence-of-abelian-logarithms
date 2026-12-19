import Q484.SignedFull.RawPair

namespace Q484.Signed
open Module
open scoped Matrix

theorem rawPair_direction {L E κ W : Type*} [Field L] [CharZero L]
    [AddCommGroup E] [Module ℚ E] [Fintype κ] [DecidableEq κ]
    [AddCommGroup W] [Module L W]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (hu : U ≠ ⊥)
    (q : κ → L) (H : Sym2 κ → L)
    (hq : ∀ i, q i = Q (c i)) (hH : ∀ i j, H s(i,j) = T (c i) (c j))
    (d m : L) (hd : d ≠ 0) (hm : m ≠ 0)
    (ω η reg : W) (dω : W ≃ₗ[L] (Fin 2 → L))
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    (raw : ∀ z : L, z = 0 ∨ z = 1 → pair reg (η + z • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        z • Matrix.vecMulVec q q)).det / m^2 /
          pair ω (η + z • ω) ^ (Fintype.card κ - 1)) :
    ∃ t : L, t ≠ 0 ∧
      (fun i : Bool => if i then -(dω reg 1) else dω reg 0) = t • basisPR Q T c := by
  have : Nonempty κ := by
    by_contra he
    apply hu
    apply eq_bot_iff.mpr
    intro x hx
    have hz : (⟨x,hx⟩ : U) = 0 := by
      apply c.repr.injective
      ext i
      exact (he ⟨i⟩).elim
    change x = 0
    exact congrArg (fun z : U => (z : E)) hz
  have hr : reg = dω reg 0 • ω + dω reg 1 •
      (algebraMap L L 0 • ω + algebraMap L L 1 • η) := by
    apply dω.injective
    simp only [map_zero, map_one, zero_smul, zero_add, one_smul, map_add, map_smul, hdω, hdη]
    funext i
    fin_cases i <;> simp
  have hp := fun z hz => rawRegulatorPair q H 0 1 d z hd m (dω reg 0) (dω reg 1)
    ω η reg pair pω pη pωη pηω hr (raw z hz)
  have h0 := hp 0 (Or.inl rfl)
  have h1 := hp 1 (Or.inr rfl)
  simp only [map_zero, mul_zero, sub_zero, zero_smul, add_zero] at h0
  simp only [map_one, mul_one, one_smul] at h1
  have hb := pair_basis q H Q T c hq hH (0 : L) 1 (-2/d) m
    (dω reg 0) (dω reg 1)
    (by simpa only [map_zero, mul_zero, add_zero, show algebraMap L L m = m from rfl] using h0)
    (by simpa only [map_one, show algebraMap L L m = m from rfl] using h1)
  have b0 := hb 0
  have b1 := hb 1
  simp only [map_zero, map_one, mul_zero, sub_zero, zero_mul, add_zero, mul_one, one_mul] at b0 b1
  refine ⟨algebraMap L L ((-2/d) ^ Fintype.card κ / m^2),
    (map_ne_zero_iff _ (algebraMap L L).injective).mpr
      (div_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hd))
        (pow_ne_zero _ hm)), ?_⟩
  funext i
  cases i
  · exact b0
  · change -(dω reg 1) = algebraMap L L ((-2/d) ^ Fintype.card κ / m^2) * basisPR Q T c true
    linear_combination b1 - b0

end Q484.Signed
