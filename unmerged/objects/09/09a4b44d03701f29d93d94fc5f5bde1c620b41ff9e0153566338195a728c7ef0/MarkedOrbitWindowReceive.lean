import Q484.HeightFull.MarkedOrbitPhysicalReceive
import Q484.HeightFull.GridSlopeGood
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L F I Z E Cp : Type} [Field L] [Field F] [Algebra L F] 
  {K : I → Type} [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)] [AddCommGroup Z] [AddCommGroup E] 
  [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
local notation "Idx" => I ⊕ (Bool × Fin 2)
open NumberField IsDedekindDomain Q484.Local
open Q484.HeightDisk Q484.Height.MarkedUnit
theorem markedOrbitWindowReceive [∀ i, Fintype (K i)] [CompleteSpace Cp] [CharZero Cp] [NumberField L] [NumberField F] (place : Ideal (𝓞 L)) [place.IsMaximal] (q : ℕ) [hq : Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp)) {N d : ℕ} [NeZero N] (cop : ¬ q ∣ N)
    (idx : Fin d ≃ Col I (PairIndex I)) (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N E ≃+ ZMod N × ZMod N)
    (g₂ g₃ : L) (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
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
    (aux : ∀ i, K i → Fin 3 → E)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (disk : ∀ v, AddSubgroup (M.map (σ v)).toAffine.Point)
    (mem : ∀ v P, P ∈ disk v ↔ P = 0 ∨
      ∃ (x y : Cp) (h : (M.map (σ v)).toAffine.Nonsingular x y), P = .some x y h ∧ (q:ℝ)^12 ≤ ‖x‖) :
    let atp := fun v => hpWindowBallBad idx Q basis β base (AddMonoidHom.id E) (hpSlopeWindow mark aux)
      ((disk v).comap ((jetPointMap M (σ v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∀ v y, let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      let P := fun i => aff (combined (base row.2.1) row.2.2 i)
      Good (K := Labels K) P (fun i j => aff (marks mark i j)) →
      (∀ i, ‖σ v (markedX (P i))‖ ≤ (q:ℝ)^12) →
      (∀ i j, ∀ w ∈ slopeWindow (aff (mark i j)) (aff ∘ aux i j),
        P (.inl i) + w ≠ 0 ∧ ‖σ v (markedX (P (.inl i) + w))‖ ≤ (q:ℝ)^12) →
      (∀ i, ‖σ v (vec row.1 row.2.1 row.2.2 i)‖ ≤ exp B) ∧
      ∀ i j, let z := σ v (tor row.1 row.2.1 row.2.2 i j)
        ‖z‖ ≤ exp (66*D)*(q:ℝ)^84 ∧ ‖z⁻¹‖ ≤ exp (66*D)*(q:ℝ)^84) →
    ∀ v y, y ∉ markedSplice place away atp (placeIndex F place v) →
    ∀ l, ‖σ v (ratio (orbitProjectiveGrid Q basis β idx 1
      (projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp (max (4*C) (max B (H+66*D+84*log q))) := by
  intro atp coords h
  apply markedOrbitPhysicalReceive place q σ cop idx Q basis β g₂ g₃ base mark aff vec tor
    C B D H hc hC u t hn hu ht fixed par away atp
  intro v y hy row P M'
  obtain ⟨good,bounds,window⟩ := gridSlopeGood (markedShort g₂ g₃) M (σ v) h1 h2 h3 h4 h6 q
    (a1 v) (a2 v) (disk v) (mem v) idx Q basis β base (AddMonoidHom.id E) mark aux aff y hy
  refine ⟨good,fun i => (bounds i).2.1.le,fun i j => ((bounds i).2.2 j).2.2.1.le,
    fun i j => ((bounds i).2.2 j).2.2.2.le,?_⟩
  exact h v y good (fun i => (bounds i).2.1.le)
    (fun i j w hw => ⟨(window i j w hw).1,(window i j w hw).2.le⟩)
#print axioms markedOrbitWindowReceive
end Q484.HeightFull
