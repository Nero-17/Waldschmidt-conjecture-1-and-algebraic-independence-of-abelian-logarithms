import N17HPInnerHJetMatch
import Q484.HeightFull.ChosenPointSection

namespace Q484.Native1421
open PowerSeries Q484.HeightGrid Q484.HeightDisk
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

/-- The two shifts are composed before using the bound on the additive coordinate. -/
theorem n17HPRecombinedJetSection (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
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
    let w := ![jetShift (jetShift X u) v 0, jetShift (jetShift Y u) v 0,
      jetShiftB (jetShiftB b u s) v t 0]
    let P := S * n17Exp (n17Inner g₂ w)
    let H := hValue (S * hExpSeries (hJetKernel (jetShift X (ξz+n*x*lz))
      (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0))) q
    (∀ k, MvPolynomial.eval w (hpXDeriv g₂ k) = jetShift X (ξz+n*x*lz) k) ∧
    n17Inner g₂ w = hJetKernel (jetShift X (ξz+n*x*lz))
      (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0) ∧
    P = S * hExpSeries (hJetKernel (jetShift (jetShift X u) v)
      (jetShiftB (jetShiftB b u s) v t 0)) ∧
    HasSum (fun m => coeff m P * q^m) H ∧
    HasSum (fun m => coeff m P⁻¹ * q^m) H⁻¹ ∧
    hValue P q = H ∧ hValue P⁻¹ q = H⁻¹ ∧ ‖H‖ = 1 := by
  intro u v s t w P H
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have bounds := jet.bound (one_le_pow₀ h1) hx hy hb hg
  have he : u + v = ξz+n*x*lz := by unfold u v; ring
  have he' : s + t = ξt+n*x*lt := by unfold s t; ring
  have hz : ‖ξz+n*x*lz‖ ≤ ((p:ℝ)^6)⁻¹ := by
    rw [← he]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have ex : jetShift (jetShift X u) v = jetShift X (ξz+n*x*lz) := by
    rw [jetShift_comp p (d:=1) (fun i => (bounds i).1) hu hv,he]
  have ey : jetShift (jetShift Y u) v = jetShift Y (ξz+n*x*lz) := by
    rw [jetShift_comp p (d:=2) (fun i => (bounds i).2.1) hu hv,he]
  have eb : jetShiftB (jetShiftB b u s) v t =
      jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) := by
    rw [jetShiftB_comp p (d:=1) s t (fun i => (bounds i).2.2) hu hv,he,he']
  have ew : w = ![jetShift X (ξz+n*x*lz) 0,jetShift Y (ξz+n*x*lz) 0,
      jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0] := by
    unfold w
    rw [ex,ey,eb]
  obtain ⟨shifted,derivs,expEq⟩ := n17HPTranslatedMatch p jet hx hy hb hg hz ht
  have inner : n17Inner g₂ w = hJetKernel (jetShift X (ξz+n*x*lz))
      (jetShiftB b (ξz+n*x*lz) (ξt+n*x*lt) 0) := by
    rw [ew]
    exact n17HPInnerHJetMatch shifted
  have series : P = S * hExpSeries (hJetKernel (jetShift (jetShift X u) v)
      (jetShiftB (jetShiftB b u s) v t 0)) := by
    unfold P
    rw [ew,ex,eb]
    exact congrArg (fun A : PowerSeries K => S * A) expEq
  have sums : HasSum (fun m => coeff m P * q^m) H ∧
      HasSum (fun m => coeff m P⁻¹ * q^m) H⁻¹ ∧ ‖H‖ = 1 := by
    rw [series]
    exact chosenPointSection p jet hx hy hb hg S hS x n ξ₀ ξz ξt lz lt q hu hv ht hq
  refine ⟨?_,inner,series,sums.1,sums.2.1,sums.1.tsum_eq,sums.2.1.tsum_eq,sums.2.2⟩
  rw [ew]
  exact derivs

#print axioms n17HPRecombinedJetSection
end
end Q484.Native1421
