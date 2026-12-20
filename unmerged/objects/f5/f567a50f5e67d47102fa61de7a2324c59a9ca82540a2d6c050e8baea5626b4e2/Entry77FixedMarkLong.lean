import Q484.CrystalFull.JetSectionEval
import Q484.CrystalFull.JetManyLong
namespace Q484.Katz
open Q484.CrystalFull
variable {K R : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CommRing R]
theorem entry77FixedMarkLong [CompleteSpace K] (e : PowerSeries R →+* K) (bound : ∀ s, ‖e s‖ ≤ 1)
    (a₁ a₃ b₂ : PowerSeries R) (x y b : Fin 2 → PowerSeries R)
    (j : Fin 2 × Fin 3) :
    ‖jetManyLongAt (fun _ => ()) e (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y b j‖ ≤ 1 / ‖(12:K)‖ := by
  have eq := congrFun (jetLong_specialize e a₁ a₃ b₂ (x j.1) (y j.1) (b j.1)) j.2
  unfold jetManyLongAt jetLongAt
  rw [← eq,norm_div]
  exact div_le_div_of_nonneg_right (bound _) (norm_nonneg _)

theorem entry77FixedMarkPair [CompleteSpace K]
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1) (u : K) (hu : ‖u‖ < 1)
    (e : PowerSeries R →+* K)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * u^n) (e s))
    (a₁ a₃ b₂ : PowerSeries R) (x y b : Fin 2 → PowerSeries R)
    (V U : Fin 2 × Fin 3 → K)
    (hV : jetManyLongAt (fun _ => ()) (i.comp PowerSeries.constantCoeff) (fun _ => a₁) (fun _ => a₃)
      (fun _ => b₂) x y b = V)
    (hU : jetManyLongAt (fun _ => ()) e (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y b = U) :
    (∀ j, ‖V j‖ ≤ 1 / ‖(12:K)‖) ∧ (∀ j, ‖U j‖ ≤ 1 / ‖(12:K)‖) := by
  rw [← hV,← hU]
  exact ⟨entry77FixedMarkLong _ (fun _ => hi _) _ _ _ _ _ _,
    entry77FixedMarkLong _ (jetSection_eval_bound i hi u hu e es) _ _ _ _ _ _⟩
#print axioms entry77FixedMarkPair
end Q484.Katz
