import Q484.SignedFull.NormalizeFraction
import Mathlib.RingTheory.Localization.FractionRing

namespace Q484.Signed
open PowerSeries

variable {L : Type*} [Field L]

/-- The two projections determine a vector even before passage to fractions. -/
theorem acRootSeries_injective (roots : Fin 2 → L) (sep : roots 0 ≠ roots 1) :
    Function.Injective (acRootSeries (fun i => (roots i)⁻¹)) := by
  intro V Z h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [acRootSeries] at h₀ h₁
  have hd : (C (roots 0)⁻¹ : PowerSeries L) - C (roots 1)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have he' := congrArg (constantCoeff (R := L)) he
    simp only [constantCoeff_C] at he'
    exact sep (inv_injective he')
  have hV : V 1 = Z 1 := by
    apply mul_left_cancel₀ hd
    linear_combination h₀ - h₁
  rw [hV] at h₀
  funext i
  fin_cases i
  · exact add_right_cancel h₀
  · exact hV

/-- Both root identities use the very same arithmetic representative,
integral class multiplier and characteristic generators. -/
theorem fraction_of_root_pair {p : ℕ} [Fact p.Prime]
    (φ : ℤ_[p] →+* L) (V Z : Fin 2 → PowerSeries L)
    (h g : PowerSeries ℤ_[p]) (e : ℕ) (roots : Fin 2 → L)
    (sep : roots 0 ≠ roots 1) (hh : PowerSeries.map φ h ≠ 0)
    (pair : ∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * PowerSeries.map φ h =
      C (φ ((p : ℤ_[p]) ^ e)) * acRootSeries (fun i => (roots i)⁻¹) Z j *
        PowerSeries.map φ g) :
    let ι := algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
    ∀ i, ι (V i) = ι (C (φ ((p : ℤ_[p]) ^ e))) * ι (Z i) *
      ι (PowerSeries.map φ g) / ι (PowerSeries.map φ h) := by
  intro ι i
  have eq : (fun k => V k * PowerSeries.map φ h) =
      (fun k => C (φ ((p : ℤ_[p]) ^ e)) * Z k * PowerSeries.map φ g) := by
    apply acRootSeries_injective roots sep
    funext j
    have hj := pair j
    simp only [acRootSeries] at hj ⊢
    linear_combination hj
  apply (eq_div_iff ((map_ne_zero_iff ι
    (IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L)))).mpr hh)).mpr
  simpa only [map_mul] using congrArg ι (congrFun eq i)

#print axioms fraction_of_root_pair
end Q484.Signed
