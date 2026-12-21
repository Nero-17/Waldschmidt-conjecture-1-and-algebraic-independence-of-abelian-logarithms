import Q484.HeightComplex.FamilyPoint
import Q484.Scales.CoordinateSize

namespace Q484.Height
open Filter Q484.Scales Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1600000

theorem hpPointBases (d k p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] {D ℓ J : ℕ} {B C : ℝ},
    D ≤ m^2 → ℓ ≤ m^2 → J ≤ m^2 → B ≤ (m:ℝ)^p → C ≤ (m:ℝ)^p →
    let r := smoothR m ^ 2
    (D:ℝ)+1 ≤ (2:ℝ)^r ∧ B ≤ (2:ℝ)^r ∧
    (Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod (m^k))) : ℝ) ≤ (2:ℝ)^r ∧
    2*(m:ℝ)^2+1 ≤ (2:ℝ)^r ∧ C*(2*(ℓ:ℝ)) ≤ (2:ℝ)^r ∧
    4*(ℓ:ℝ)+1 ≤ (2:ℝ)^r := by
  filter_upwards [eventually_ge_atTop 5, family_point_poly 3, family_point_poly p,
    family_point_poly (p+3), family_point_poly (2*d+k*d)] with m hm h3 hp hc hz
  intro _ D ℓ J B C hD hℓ hJ hB hC r
  have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hD' : (D:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hD
  have hℓ' : (ℓ:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hℓ
  have hsq : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (by linarith)
  have hbig : 5*(m:ℝ)^2 ≤ (m:ℝ)^3 := by
    rw [pow_succ (m:ℝ) 2, mul_comm 5]
    exact mul_le_mul_of_nonneg_left hm' (sq_nonneg _)
  refine ⟨le_trans (by linarith) h3, hB.trans hp, ?_, le_trans (by linarith) h3,
    ?_, le_trans (by linarith) h3⟩
  · refine le_trans ?_ hz
    have hgrid : Fintype.card (Multiplicative (Fin d → ZMod (m^k))) = (m^k)^d := by
      rw [Fintype.card_congr (show Multiplicative (Fin d → ZMod (m^k)) ≃ (Fin d → ZMod (m^k)) from
        ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩)]
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [Fintype.card_prod, hgrid, pow_add, pow_mul, pow_mul]
    exact_mod_cast Nat.mul_le_mul_right ((m^k)^d)
      ((coordinate_jet_bound d J).trans (Nat.pow_le_pow_left hJ d))
  · refine le_trans ?_ hc
    rw [pow_add]
    exact mul_le_mul hC (by linarith) (by positivity) (by positivity)

end Q484.Height
