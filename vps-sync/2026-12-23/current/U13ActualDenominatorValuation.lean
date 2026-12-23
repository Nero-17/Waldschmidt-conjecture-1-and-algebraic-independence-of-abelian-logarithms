import U13ActualOpenPole
import Q484.Height.BernardiSquare

namespace Q484.Height
local instance u13DenPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3000000

theorem u13_actual_denominator_valuation (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      ∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        let d := Nat.sqrt (bernardiX A).den
        let t := -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
        bernardiY A ≠ 0 ∧ ‖t‖ < 1 ∧ ‖(bernardiY A : ℚ_[p.val])⁻¹‖ < 1 ∧
        bernardiVal p.val (bernardiX A) < 0 ∧ p.val ∣ (bernardiX A).den ∧
        0 < d ∧ (bernardiX A).den = d^2 ∧ t ≠ 0 ∧
        (d : ℚ_[p.val]).valuation = t.valuation ∧
        ∃ u : ℚ_[p.val], (d : ℚ_[p.val]) = t * u ∧ ‖u‖ = 1 := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  obtain ⟨U,hU,hzero,pole⟩ := u13_actual_open_pole W p hW
  refine ⟨U,hU,hzero,?_⟩
  intro A ha hA d t
  obtain ⟨ny,small,sy,hx,dvd⟩ := pole A ha hA
  have nx : bernardiX A ≠ 0 := by
    intro hz
    simp [hz] at hx
  obtain ⟨pt,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
    Function.injective_id A ha
  have eq : (W.map (Int.castRingHom ℚ)).Equation (bernardiX A) (bernardiY A) := pt.1
  obtain ⟨m,hm,hsq⟩ := bernardi_square W eq
  have md : m = d := Nat.eq_sqrt'.mpr ⟨hsq.ge, by rw [hsq]; nlinarith⟩
  rw [md] at hm hsq
  have bal := bernardi_pole_balance _ eq (bernardiVal p.val)
    (bernardiVal_int_nonneg p.val W.a₁) (bernardiVal_int_nonneg p.val W.a₂)
    (bernardiVal_int_nonneg p.val W.a₃) (bernardiVal_int_nonneg p.val W.a₄)
    (bernardiVal_int_nonneg p.val W.a₆) hx
  have den := bernardi_denom p.val (bernardiX A) d hm hsq
  rw [min_eq_right hx.le, bernardiVal_eq p.val _ nx] at den
  rw [bernardiVal_eq p.val _ nx, bernardiVal_eq p.val _ ny] at bal
  norm_cast at bal den
  have nt : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast nx))
    (by exact_mod_cast ny)
  have nd : (d : ℚ_[p.val]) ≠ 0 := by exact_mod_cast hm.ne'
  have same : (d : ℚ_[p.val]).valuation = t.valuation := by
    unfold t
    rw [← Rat.cast_natCast, ← Rat.cast_neg, ← Rat.cast_div, Padic.valuation_ratCast,
      Padic.valuation_ratCast, padicValRat.div (neg_ne_zero.mpr nx) ny, padicValRat.neg]
    -- norm_cast has already expressed the denominator in den by its multiplicity.
    rw [padicValRat.of_nat]
    omega
  have smallt : ‖t‖ < 1 := by
    unfold t
    rw [neg_div, norm_neg]
    exact small
  refine ⟨ny,smallt,sy,hx,dvd,hm,hsq,nt,same,(d : ℚ_[p.val]) / t,
    (mul_div_cancel₀ _ nt).symm,?_⟩
  have normeq : ‖(d : ℚ_[p.val])‖ = ‖t‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation nd, Padic.norm_eq_zpow_neg_valuation nt, same]
  rw [norm_div,normeq,div_self (norm_ne_zero_iff.mpr nt)]

#print axioms u13_actual_denominator_valuation
end Q484.Height
