import Q484.SignedFull.DirectPsiOrbitRecv
import Q484.SignedFull.DirectPsiOrbitDenHeight
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Height.MarkedProjection
open scoped NumberField Classical
set_option maxHeartbeats 1800000
variable {I J F Base Y : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (q : ℕ) [hq : Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] [DecidableEq Y]

theorem rawWindowMaskedReceive
    (x : Y → ChosenGenerator I J → F) (c : I → F) (row col : J → I)
    (u : Y → I → Fin 3 → F) (ρ : Y → J → Bool → F) (ok : Y → Prop)
    (acceptedBad bad : FinitePlace F → Finset Y)
    (agree : ∀ v ∈ receivingPlaces F place, bad v = acceptedBad v)
    (L : ↥(primesOverFinset place (𝓞 F)) → Type) [∀ v, NormedField (L v)]
    (τ : ∀ v, receiveField F q place v →+* L v) (hτ : ∀ v t, ‖τ v t‖ = ‖t‖)
    (bounds : ∀ v y, y ∉ acceptedBad (placeIndex F place v) → ok y →
      let σ := (τ v).comp (algebraMap F (receiveField F q place v))
      (∀ a, ‖σ (x y (.inl a))‖ ≤ 1) ∧
      (∀ i r, ‖σ (x y (.inr (.inl (.inr i,r))))‖ ≤ (q:ℝ)^6) ∧
      (∀ i r, ‖σ (u y i r)‖ ≤ (q:ℝ)^6) ∧
      (∀ j s, ‖σ (ρ y j s)‖ = 1) ∧
      (∀ i, (q:ℝ)^12 ≤ ‖σ ((c i)⁻¹)‖)) :
    let pt := fun y => if ok y then rawPsiPoint (x y) c row col (u y) (ρ y) else 0
    ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ∀ j, ‖σ (pt y j)‖ ≤ Real.exp (6 * Real.log q) := by
  intro pt v y hy σ j
  have hq₂ : 2 ≤ (q:ℝ) := by exact_mod_cast hq.out.two_le
  have hU : 0 ≤ 6 * Real.log q := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  by_cases ho : ok y
  · let w := (receivingIndex F place).symm v
    have hv : placeIndex F place w = v.val := receivingIndex_val F place v
    rw [agree v.val v.property] at hy
    obtain ⟨hx,hz,hu,hr,hc⟩ := bounds w y (by rwa [hv]) ho
    have he : Real.exp (6 * Real.log q) = (q:ℝ)^6 := by
      rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by linarith : 0 < (q:ℝ))]
    simp only [pt,if_pos ho]
    rw [← hτ w]
    exact rawPsiPoint_recv (x y) ((τ w).comp σ) c row col (u y) (ρ y) hq₂ hU
      (fun a => (hx a).trans (Real.one_le_exp hU))
      (fun i r => (hz i r).trans he.ge) (fun i r => (hu i r).trans he.ge)
      (fun j s => (hr j s).le.trans (Real.one_le_exp hU)) (fun i => hu i 0) hc j
  · simp [pt,ho,(Real.exp_pos _).le]
#print axioms rawWindowMaskedReceive
end Q484.Signed.Direct
