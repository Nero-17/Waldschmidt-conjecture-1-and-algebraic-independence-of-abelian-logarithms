import Q484.HeightFull.MarkedUnitSlopeWindow
import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.ChosenJinScaleGeometry

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Height.MarkedProjection Real NumberField
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

theorem actualTorusFeeSide (v : FinitePlace F) (t x : F) (δ l : ℝ)
    (hl : 0 ≤ l) (hx : v x ≤ exp (2*l))
    (chart : v t ≤ exp δ ∨ (0 < v x ∧ v (t^2/x) ≤ exp (2*δ))) :
    v t ≤ exp (δ+l) := by
  rcases chart with h | ⟨hp,h⟩
  · exact h.trans (exp_le_exp.mpr (le_add_of_nonneg_right hl))
  rw [map_div₀, map_pow] at h
  have hs : (v t)^2 ≤ (exp (δ+l))^2 := by
    calc
      _ ≤ exp (2*δ) * v x := (div_le_iff₀ hp).mp h
      _ ≤ exp (2*δ) * exp (2*l) := mul_le_mul_of_nonneg_left hx (exp_pos _).le
      _ = _ := by rw [← exp_add, sq, ← exp_add]; congr 1; ring
  nlinarith [exp_pos (δ+l)]

theorem actualTorusFeeWindow {G I : Type} [AddCommGroup G] {K : I → Type}
    (v : FinitePlace F) (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (Q : I → G) (mark : ∀ i, K i → G) (aux : ∀ i, K i → Fin 3 → G)
    (X : G → F) (tor : ∀ i, K i → F)
    (good : Good Q mark)
    (window : ∀ i k, ∀ x ∈ slopeWindow (mark i k) (aux i k), Q i+x ≠ 0 →
      v (X (Q i+x)) ≤ exp (2*log ((v (m:F))⁻¹)))
    (direct : ∀ i k, v (tor i k) ≤ exp δ ∨
      (0 < v (X (Q i)) ∧ v ((tor i k)^2/X (Q i)) ≤ exp (2*δ)))
    (inverse : ∀ i k, v ((tor i k)⁻¹) ≤ exp δ ∨
      (0 < v (X (Q i+mark i k)) ∧ v (((tor i k)⁻¹)^2/X (Q i+mark i k)) ≤ exp (2*δ))) :
    ∀ i k, log (max 1 (max (v (tor i k)) (v ((tor i k)⁻¹)))) ≤
      66*δ + 14*log ((v (m:F))⁻¹) := by
  classical
  intro i k
  have hn : v (m:F) ≤ 1 :=
    (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v)
  have hl : 0 ≤ log ((v (m:F))⁻¹) := by
    rw [log_inv]
    exact neg_nonneg.mpr (log_nonpos (NonnegHomClass.apply_nonneg v _) hn)
  have hz : v (X (Q i)) ≤ exp (2*log ((v (m:F))⁻¹)) := by
    simpa only [add_zero] using window i k 0 (by simp [slopeWindow])
      (by simpa only [add_zero] using (good i).1)
  have hp := window i k (mark i k) (by simp [slopeWindow])
    (fun h => ((good i).2 k).2 (eq_neg_of_add_eq_zero_left h))
  have h₁ := actualTorusFeeSide v _ _ _ _ hl hz (direct i k)
  have h₂ := actualTorusFeeSide v _ _ _ _ hl hp (inverse i k)
  have hb := max_le (one_le_exp_iff.mpr (add_nonneg hδ hl)) (max_le h₁ h₂)
  have hpos : 0 < max 1 (max (v (tor i k)) (v ((tor i k)⁻¹))) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ((log_le_iff_le_exp hpos).mpr hb).trans (by linarith)

#print axioms actualTorusFeeWindow
end Q484.HeightFull
