import Q484.MixedSlots.ThreeGridDInverseN7
namespace Q484.Crystal.NeroFirstCopy
open scoped Matrix Classical
noncomputable section
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

def threeGridDMaxN7 (Ω₀ : M₂) : ℝ :=
  max (max ‖Ω₀ 0 0‖ ‖Ω₀ 0 1‖) (max ‖Ω₀ 1 0‖ ‖Ω₀ 1 1‖)

theorem threeGridDMaxEntryN7 (Ω₀ : M₂) (a b : Fin 2) :
    ‖Ω₀ a b‖ ≤ threeGridDMaxN7 Ω₀ := by
  unfold threeGridDMaxN7
  fin_cases a <;> fin_cases b
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem threeGridDMaxNonnegN7 (Ω₀ : M₂) : 0 ≤ threeGridDMaxN7 Ω₀ :=
  (norm_nonneg _).trans (threeGridDMaxEntryN7 Ω₀ 0 0)

theorem threeGridDDirectionNormN7 {I J : Type} {d : ℕ}
    (e : Coord I J ≃ Fin d) (δ : ℂ) (Ω₀ : M₂)
    (hΩ : IsUnit Ω₀.det)
    (htan : (receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)).det ≠ 0)
    (i : Label I J) (x : Fin d → ℂ) :
    let D := receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)
    ∀ a : Fin 2, ‖threeGridDReadN7 e δ D i a x‖ ≤ 2 * threeGridDMaxN7 Ω₀ * ‖x‖ := by
  intro D a
  have h := congrFun (threeGridDInverseN7 e δ (fun _ => Ω₀) (fun _ => hΩ) htan i x) a
  change ‖δ * (D⁻¹).mulVec x (threeGridDSlotN7 e i a)‖ ≤ _
  change δ * (D⁻¹).mulVec x (threeGridDSlotN7 e i a) =
    Ω₀.mulVec (fun b => x (threeGridDSlotN7 e i b)) a at h
  rw [h]
  have bound (b : Fin 2) : ‖Ω₀ a b * x (threeGridDSlotN7 e i b)‖ ≤ threeGridDMaxN7 Ω₀ * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul (threeGridDMaxEntryN7 Ω₀ a b) (norm_le_pi_norm x _)
      (norm_nonneg _) (threeGridDMaxNonnegN7 Ω₀)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (bound 0) (bound 1)).trans_eq (by ring))

#print axioms threeGridDMaxNonnegN7
#print axioms threeGridDDirectionNormN7
end
end Q484.Crystal.NeroFirstCopy
