import Q484.Crystal.TraceTransportDet
import Q484.CrystalFull.JetFrameData
import Q484.CrystalFull.JetShiftSum

namespace Q484.CrystalFull
open Matrix PowerSeries
variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem jetShiftDet (u : K) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (h : ∀ i j, L i j ∈ jetConvergent u)
    {α β k : PowerSeries K} (hl : L.map derivative = !![α,β;-k,-α] * L)
    (init : L.map constantCoeff = 1) :
    (jetEndpointMatrix u L h).det = 1 := by
  have hd := Q484.Crystal.trace_transport_det_map _ L hl init
    (by simp [Matrix.trace_fin_two])
  let P : Matrix (Fin 2) (Fin 2) (jetConvergent u) :=
    Matrix.of fun i j => ⟨L i j,h i j⟩
  have hp : P.det = 1 := by
    apply Subtype.ext
    rw [Matrix.det_fin_two]
    rw [Matrix.det_fin_two] at hd
    exact hd
  exact Q484.Crystal.trace_transport_det_image P hp (jetAt u)

theorem jetShiftInverse (u : K) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (h : ∀ i j, L i j ∈ jetConvergent u)
    {α β k : PowerSeries K} (hl : L.map derivative = !![α,β;-k,-α] * L)
    (init : L.map constantCoeff = 1) :
    jetEndpointMatrix u L h * (jetEndpointMatrix u L h)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [jetShiftDet u L h hl init]
  exact isUnit_one

omit [CharZero K] [IsUltrametricDist K] in
theorem jetShiftPositive (f : PowerSeries K)
    {q : ℝ} (hf : ∀ n : ℕ, ‖coeff n f‖ ≤ q*((n:ℝ)+1))
    (n : ℕ) (hn : 0 < n) : ‖coeff n f‖ ≤ (2*q)*n := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hf 0)
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (hf n).trans (by nlinarith [mul_le_mul_of_nonneg_left h hq])

variable [CompleteSpace K]

omit [CharZero K] in
theorem jetShiftConvergent (u : K) (hu : ‖u‖ < 1) (f : PowerSeries K)
    {q : ℝ} (hf : ∀ n : ℕ, ‖coeff n f‖ ≤ q*((n:ℝ)+1)) :
    f ∈ jetConvergent u := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hf 0)
  rw [mem_jetConvergent]
  refine (jetShiftSum (norm_nonneg u) hu hq _ ?_).1
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hf n) (by positivity)

noncomputable def jetShiftFrame (u : K) (hu : ‖u‖ < 1)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    {α β k : PowerSeries K} (hl : L.map derivative = !![α,β;-k,-α] * L)
    (init : L.map constantCoeff = 1)
    {q : ℝ} (bound : ∀ i j (n : ℕ), ‖coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (c : jetConvergent u) (ξ : σ → Fin 2 → K) : JetFrameData σ K u :=
  let h := fun i j => jetShiftConvergent u hu (L i j) (bound i j)
  ⟨L,(jetEndpointMatrix u L h)⁻¹,ξ,c,init,h,jetShiftInverse u L h hl init⟩

end Q484.CrystalFull
