import Q484.CrystalFull.JetReceivingRadius
import Q484.CrystalFull.JetDirectionBound

namespace Q484.CrystalFull
open Matrix PowerSeries
variable {F K : Type*} [Field F]

noncomputable def jetMovingColumn (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (v : Fin 2 → F) (i : Fin 2) : PowerSeries F :=
  L i 0 * C (v 0) + L i 1 * C (v 1)

theorem jetMovingColumn_flow (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (α β k : PowerSeries F) (v : Fin 2 → F)
    (flow : L.map derivative = !![α,β;-k,-α] * L) :
    derivative (jetMovingColumn L v 0) = α*jetMovingColumn L v 0+β*jetMovingColumn L v 1 ∧
    derivative (jetMovingColumn L v 1) = -k*jetMovingColumn L v 0-α*jetMovingColumn L v 1 := by
  have row (i j : Fin 2) : derivative (L i j) =
      !![α,β;-k,-α] i 0 * L 0 j + !![α,β;-k,-α] i 1 * L 1 j := by
    change (L.map derivative) i j = _
    rw [flow,Matrix.mul_apply,Fin.sum_univ_two]
  constructor <;> simp [jetMovingColumn,Derivation.leibniz,row] <;> ring

theorem jetMovingColumn_center (L : Matrix (Fin 2) (Fin 2) (PowerSeries F))
    (v : Fin 2 → F) (init : L.map constantCoeff = 1) (i : Fin 2) :
    constantCoeff (jetMovingColumn L v i) = v i := by
  have h (a b : Fin 2) : constantCoeff (L a b) = (1 : Matrix (Fin 2) (Fin 2) F) a b :=
    congrArg (fun M => M a b) init
  fin_cases i <;> simp [jetMovingColumn,h,Matrix.one_apply]

variable [NormedField K] [IsUltrametricDist K]
theorem jetMovingColumn_bound (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (v : Fin 2 → K) {ρ q M N : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1)
    (hc : ∀ i j, ‖coeff 0 (L i j)‖ ≤ M)
    (hp : ∀ i j (n : ℕ), 0 < n → ‖coeff n (L i j)‖ ≤ q*n)
    (hv : ∀ i, ‖v i‖ ≤ N) (i : Fin 2) :
    JetSeriesBound ρ (max M (q*ρ/(1-ρ))*N) (jetMovingColumn L v i) := by
  intro n
  have part (j : Fin 2) :
      ‖coeff n (L i j * C (v j))‖*ρ^n ≤ max M (q*ρ/(1-ρ))*N := by
    rw [coeff_mul_C,norm_mul,mul_right_comm]
    have h := jetDirectionBoundSharp (L i j) hr hr1 (hc i j) (hp i j) n
    exact mul_le_mul h (hv j) (norm_nonneg _) (le_trans (by positivity) h)
  rw [jetMovingColumn,map_add]
  apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr.le n)).trans
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le n)]
  exact max_le (part 0) (part 1)

end Q484.CrystalFull
