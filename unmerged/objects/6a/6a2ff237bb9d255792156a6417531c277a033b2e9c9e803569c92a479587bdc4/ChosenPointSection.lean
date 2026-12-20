import Q484.HeightFull.JetShiftCompose
import Q484.HeightDisk.DiskValue
import Q484.HeightDisk.TranslatedDisk

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true

theorem chosenPointSection (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {X Y b : ℕ → K} {g₂ : K} (jet : HJet X Y b g₂)
    (hx : ‖X 0‖ ≤ (p : ℝ)^3) (hy : ‖Y 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p : ℝ)^3)^3)
    (S : PowerSeries K) (hS : UnitBound ((p:ℝ)^3) S)
    (x n ξ₀ ξz ξt lz lt q : K)
    (hu : ‖ξz - n * ξ₀ * lz‖ ≤ ((p:ℝ)^6)⁻¹)
    (hv : ‖n * (x+ξ₀) * lz‖ ≤ ((p:ℝ)^6)⁻¹)
    (ht : ‖ξt + n*x*lt‖ ≤ ((p:ℝ)^6)⁻¹)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    let u := ξz - n * ξ₀ * lz
    let v := n * (x+ξ₀) * lz
    let s := ξt - n * ξ₀ * lt
    let t := n * (x+ξ₀) * lt
    let P := S * hExpSeries (hJetKernel (jetShift (jetShift X u) v)
      (jetShiftB (jetShiftB b u s) v t 0))
    let H := hValue (S * hExpSeries (hJetKernel (jetShift X (ξz+n*x*lz))
      (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0))) q
    HasSum (fun m => coeff m P * q^m) H ∧
      HasSum (fun m => coeff m P⁻¹ * q^m) H⁻¹ ∧ ‖H‖ = 1 := by
  intro u v s t P H
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have h := jet.bound (one_le_pow₀ h1) hx hy hb hg
  have he : u + v = ξz+n*x*lz := by unfold u v; ring
  have he' : s + t = ξt+n*x*lt := by unfold s t; ring
  have hz : ‖ξz+n*x*lz‖ ≤ ((p:ℝ)^6)⁻¹ := by
    rw [← he]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have hp' : P = S * hExpSeries (hJetKernel (jetShift X (ξz+n*x*lz))
      (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0)) := by
    unfold P
    rw [jetShift_comp p (d:=1) (fun i => (h i).1) hu hv,
      jetShiftB_comp p (d:=1) s t (fun i => (h i).2.2) hu hv,he,he']
  have hP : UnitBound ((p:ℝ)^5) P := by
    rw [hp']
    obtain ⟨hX,_,hB⟩ := translateJet_bounds p jet hx hy hb hg hz ht
    exact kernel_unit p _ _ _ hX hB hS
  have heq : H = hValue P q := by rw [hp']
  rw [heq]
  obtain ⟨d,di⟩ := hP.disk h2 le_rfl
  obtain ⟨a,ha,_⟩ := d q hq
  obtain ⟨c,hc,_⟩ := di q hq
  have hi : hValue P⁻¹ q = (hValue P q)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hP.hValue_inv h2 hq)
  refine ⟨ha.summable.hasSum,?_,d.norm_hValue hq⟩
  rw [← hi]
  exact hc.summable.hasSum

#print axioms chosenPointSection
end Q484.HeightDisk
