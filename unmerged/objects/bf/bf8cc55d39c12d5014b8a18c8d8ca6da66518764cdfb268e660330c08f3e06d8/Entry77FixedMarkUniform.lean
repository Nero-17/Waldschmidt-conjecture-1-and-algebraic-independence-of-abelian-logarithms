import Q484.Katz.Entry77FixedSeriesUniform
import Q484.CrystalFull.JetManyLong
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.CrystalFull MvPowerSeries
open scoped Classical
variable {K L R : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [Field L] {d : ℕ} [CommRing R]
set_option maxHeartbeats 2400000
set_option Elab.async false

theorem entry77FixedMarkLong [CompleteSpace K] (e : PowerSeries R →+* K) (bound : ∀ s, ‖e s‖ ≤ 1)
    (a₁ a₃ b₂ : PowerSeries R) (x y b : Fin 2 → PowerSeries R)
    (j : Fin 2 × Fin 3) :
    ‖jetManyLongAt (fun _ => ()) e (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y b j‖ ≤ 1 / ‖(12:K)‖ := by
  have eq := congrFun (jetLong_specialize e a₁ a₃ b₂ (x j.1) (y j.1) (b j.1)) j.2
  unfold jetManyLongAt jetLongAt
  rw [← eq,norm_div]
  exact div_le_div_of_nonneg_right (bound _) (norm_nonneg _)

def entry77MarkValues {F : Type} [Field F] (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (j : Fin 2 × Fin 3) : K :=
  ![σ (v.W (none,j.1)),σ (v.W' (none,j.1)),σ (v.B (none,j.1))] j.2

theorem entry77FixedMarkUniform [CompleteSpace K] (φ : L →+* K) (g₂ : Entry77Axes → L)
    (a : Fin d → Frame Entry77Labels L) {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [Algebra L F] (σ : F →+* K)
      (v : Values (F:=F) Entry77Labels), (∀ x, σ (algebraMap L F x) = φ x) →
      ‖σ v.X‖ ≤ A →
      ∀ (e : PowerSeries R →+* K), (∀ s, ‖e s‖ ≤ 1) →
      ∀ (a₁ a₃ b₂ : PowerSeries R) (x y b : Fin 2 → PowerSeries R),
      jetManyLongAt (fun _ => ()) e (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y b = entry77MarkValues σ v →
      ∀ i (m : Fin d →₀ ℕ), ‖coeff m (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C*((m.degree:ℝ)+1)) := by
  obtain ⟨C,hC,run⟩ := entry77FixedSeriesUniform φ g₂ a (ha.trans (le_max_left A (1 / ‖(12:K)‖)))
  refine ⟨C,hC,?_⟩
  intro F _ _ σ v compat hx e bound a₁ a₃ b₂ x y b eq
  have h (j : Fin 2 × Fin 3) : ‖entry77MarkValues σ v j‖ ≤ max A (1 / ‖(12:K)‖) := by
    rw [← eq]
    exact (entry77FixedMarkLong e bound a₁ a₃ b₂ x y b j).trans (le_max_right _ _)
  exact run F σ v compat (hx.trans (le_max_left _ _)) (fun j => h (j,0)) (fun j => h (j,1)) (fun j => h (j,2))

#print axioms entry77FixedMarkUniform
end Q484.Katz
