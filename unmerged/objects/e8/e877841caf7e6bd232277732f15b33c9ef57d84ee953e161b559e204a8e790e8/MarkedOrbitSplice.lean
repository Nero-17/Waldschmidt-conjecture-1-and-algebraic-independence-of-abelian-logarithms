import Q484.HeightFull.MarkedOrbitReceive
import Q484.HeightFull.MarkedSplice
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L F I Z E Cp : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  [LinearOrder I] [AddCommGroup Z] [AddCommGroup E] {K : I → Type}
  [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
local notation "Idx" => I ⊕ (Bool × Fin 2)
open NumberField IsDedekindDomain Q484.Local
theorem markedOrbitSplice [NumberField L] [NumberField F] (place : Ideal (𝓞 L)) [place.IsMaximal] (q : ℕ) [hq : Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp)) {N d : ℕ} [NeZero N] (cop : ¬ q ∣ N)
    (idx : Fin d ≃ Col I (PairIndex I)) (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N E ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine L) (base : Z → I → E) (mark : ∀ i, K i → E)
    (aff : E → Point (W.baseChange F))
    (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
    (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
    (C B U : ℝ) (hc : 0 ≤ C)    (away : FinitePlace F → Finset (Fin d → ZMod N))
    (atp : ↥(primesOverFinset place (𝓞 F)) → Finset (Fin d → ZMod N)) :
    let coords := gridPhysicalFamily W base mark aff ZMod.val N vec tor
    (∀ v y, y ∉ atp v →
      let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      let a := coords row.1 row.2.1 row.2.2
      Good (combined (base row.2.1) row.2.2) (marks mark) →
      (∀ z, markedCurveOutputs a z → ‖σ v z‖ ≤ exp C) ∧
      (∀ i, ‖σ v (vec row.1 row.2.1 row.2.2 i)‖ ≤ exp B) ∧
      ∀ i j, ‖σ v (a.Y i j)‖ ≤ exp U ∧ ‖σ v ((a.Y i j)⁻¹)‖ ≤ exp U) →
    ∀ v y, y ∉ markedSplice place away atp (placeIndex F place v) →
    ∀ l, ‖σ v (ratio (orbitProjectiveGrid Q basis β idx 1
      (projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤ exp (max C (max B U)) := by
  intro coords localBounds v y hy
  rw [markedSpliceAt] at hy
  have h := localBounds v y hy
  exact markedOrbitReceive q (σ v) cop idx Q basis β W base mark aff vec tor C B U hc
    (Multiplicative.ofAdd y) (fun ho => (h ho).1) (fun ho => (h ho).2.1) (fun ho => (h ho).2.2)
#print axioms markedOrbitSplice
end Q484.HeightFull
