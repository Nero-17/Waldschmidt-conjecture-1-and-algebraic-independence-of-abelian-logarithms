import Q484.HeightFull.ChosenPointShift
namespace Q484.HeightDisk
open Q484.HeightGrid NormedSpace
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
set_option maxHeartbeats 1200000

theorem chosenPointRecombine [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {X Y b : ℕ → K} {g₂ : K} (jet : HJet X Y b g₂)
    (hx : ‖X 0‖ ≤ (p : ℝ)^3) (hy : ‖Y 0‖ ≤ ((p : ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p : ℝ)^3) (hg : ‖g₂ / 2‖ ≤ ((p : ℝ)^3)^3)
    (x n ξ₀ ξz ξt lz lt : K) (a : ℕ)
    (hu : ‖ξz - n * ξ₀ * lz‖ ≤ ((p:ℝ)^6)⁻¹)
    (hv : ‖n * (x+ξ₀) * lz‖ ≤ ((p:ℝ)^6)⁻¹) :
    let u := ξz - n * ξ₀ * lz
    let v := n * (x+ξ₀) * lz
    let s := ξt - n * ξ₀ * lt
    let t := n * (x+ξ₀) * lt
    HasSum (fun j : ℕ => jetShift X u (a+j) / (j.factorial : K) * v^j)
      (jetShift X (ξz+n*x*lz) a) ∧
    HasSum (fun j : ℕ => jetShift Y u (a+j) / (j.factorial : K) * v^j)
      (jetShift Y (ξz+n*x*lz) a) ∧
    HasSum (fun j : ℕ => jetShiftB b u s (a+j) / (j.factorial : K) * v^j +
      if j = 0 ∧ a = 0 then t else 0) (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) a) := by
  intro u v s t
  have h := jet.bound (one_le_pow₀ (by exact_mod_cast hp.out.one_le : 1 ≤ (p:ℝ))) hx hy hb hg
  rw [show ξz+n*x*lz = u+v by unfold u v; ring, show ξt+n*x*lt = s+t by unfold s t; ring]
  exact ⟨chosenPointShift p (d:=1) a (fun i => (h i).1) hu hv,
    chosenPointShift p (d:=2) a (fun i => (h i).2.1) hu hv,
    chosenPointShiftB p (d:=1) a s t (fun i => (h i).2.2) hu hv⟩

theorem chosenTorusRecombine (ρ H x n ξ₀ ξz ξt ξc χ q g : K)
    (hu : ξc - χ*ξz + q*ξt - n*ξ₀*g ∈ Metric.eball (0 : K) (expSeries K K).radius)
    (hv : n*(x+ξ₀)*g ∈ Metric.eball (0 : K) (expSeries K K).radius) :
    HasSum (fun j : ℕ => ρ * exp (ξc - χ*ξz + q*ξt - n*ξ₀*g) *
      ((n*(x+ξ₀)*g)^j / (j.factorial : K)) * H)
      (ρ * exp (ξc - χ*ξz + q*ξt + n*x*g) * H) := by
  rw [show ξc - χ*ξz + q*ξt + n*x*g =
    (ξc - χ*ξz + q*ξt - n*ξ₀*g) + n*(x+ξ₀)*g by ring]
  exact (chosenTorusShift ρ _ _ hu hv).mul_right H

#print axioms chosenPointRecombine
#print axioms chosenTorusRecombine
end Q484.HeightDisk
