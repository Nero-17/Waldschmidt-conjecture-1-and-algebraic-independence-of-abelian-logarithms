import Q484.HeightFull.MarkedOrbitSplice
import Q484.HeightFull.MarkedPhysicalCurveReceive
import Q484.HeightFull.MarkedParameterReceive
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L F I Z E Cp : Type} [Field L] [Field F] [Algebra L F] 
  {K : I → Type} [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)] [AddCommGroup Z] [AddCommGroup E] 
  [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
local notation "Idx" => I ⊕ (Bool × Fin 2)
open NumberField IsDedekindDomain Q484.Local
theorem markedOrbitPhysicalReceive [NumberField L] [NumberField F] (place : Ideal (𝓞 L)) [place.IsMaximal] (q : ℕ) [hq : Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp)) {N d : ℕ} [NeZero N] (cop : ¬ q ∣ N)
    (idx : Fin d ≃ Col I (PairIndex I)) (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N E ≃+ ZMod N × ZMod N)
    (g₂ g₃ : L) (base : Z → I → E) (mark : ∀ i, K i → E)
    (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
    (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
    (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
    (C B D H : ℝ) (hc : 0 ≤ C) (hC : (q:ℝ)^12 ≤ exp C)
    (u t : ∀ i, Labels K i → L)
    (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
    (fixed : ∀ v j, ‖σ v (algebraMap L F (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j))‖ ≤ exp C)
    (par : ∀ v i j, ‖σ v (gridParameter (markedShort g₂ g₃) (aff (marks mark i j)))‖ ≤ exp H ∧
      ‖(σ v (gridParameter (markedShort g₂ g₃) (aff (marks mark i j))))⁻¹‖ ≤ exp H)
        (away : FinitePlace F → Finset (Fin d → ZMod N))
    (atp : ↥(primesOverFinset place (𝓞 F)) → Finset (Fin d → ZMod N)) :
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∀ v y, y ∉ atp v →
      let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      let P := fun i => aff (combined (base row.2.1) row.2.2 i)
      let M := fun i j => aff (marks mark i j)
      Good (K := Labels K) P M ∧
      (∀ i, ‖σ v (markedX (P i))‖ ≤ (q:ℝ)^12) ∧
      (∀ i j, ‖σ v (markedX (P i + M i j))‖ ≤ (q:ℝ)^12) ∧
      (∀ i j, ‖σ v (markedX (P i - M i j))‖ ≤ (q:ℝ)^12) ∧
      (∀ i, ‖σ v (vec row.1 row.2.1 row.2.2 i)‖ ≤ exp B) ∧
      ∀ i j, let z := σ v (tor row.1 row.2.1 row.2.2 i j)
        ‖z‖ ≤ exp (66*D)*(q:ℝ)^84 ∧ ‖z⁻¹‖ ≤ exp (66*D)*(q:ℝ)^84) →
    ∀ v y, y ∉ markedSplice place away atp (placeIndex F place v) →
    ∀ l, ‖σ v (ratio (orbitProjectiveGrid Q basis β idx 1
      (projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp (max (4*C) (max B (H+66*D+84*log q))) := by
  intro coords h
  apply markedOrbitSplice place q σ cop idx Q basis β (markedShort g₂ g₃) base mark aff vec tor
    (4*C) B (H+66*D+84*log q) (by positivity) away atp
  intro v y hy row a _
  obtain ⟨good,hx,hp,hm,hb,htor⟩ := h v y hy
  let P := fun i => aff (combined (base row.2.1) row.2.2 i)
  let M := fun i j => aff (marks mark i j)
  let b := vec row.1 row.2.1 row.2.2
  let c := tor row.1 row.2.1 row.2.2
  refine ⟨markedPhysicalCurveReceive g₂ g₃ row.1.val N P M b c u t good hn hu ht
    (σ v) q 0 C hc hC (by rw [norm_zero]; positivity) (fixed v)
    (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hp)
    (by simpa only [sub_zero] using hm),hb,?_⟩
  exact fun i j => markedParameterReceiveY (markedShort g₂ g₃) row.1.val N P M b c
    (σ v) i j D q H (by exact_mod_cast hq.out.pos) (par v i j) (htor i j)
#print axioms markedOrbitPhysicalReceive
end Q484.HeightFull


