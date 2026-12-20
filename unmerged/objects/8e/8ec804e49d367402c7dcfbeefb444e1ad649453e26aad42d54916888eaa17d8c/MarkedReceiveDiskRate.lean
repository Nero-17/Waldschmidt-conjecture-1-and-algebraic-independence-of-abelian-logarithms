import Q484.HeightFull.MarkedReceiveDisk
import Q484.HeightFull.HpSlopeWindow
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1600000
open NumberField IsDedekindDomain Q484.Local Finset
theorem markedReceiveDiskRate {L F B Cp : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [DecidableEq F] [AddCommGroup B] [NontriviallyNormedField Cp] [CharZero Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (g₂ g₃ : L) (place : Ideal (𝓞 L)) [place.IsMaximal] (σ : ↥(primesOverFinset place (𝓞 F)) → F →+* Cp) (aff : B →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (a3 : ∀ v, ‖σ v M.a₃‖ ≤ 1) (a4 : ∀ v, ‖σ v M.a₄‖ ≤ 1)
    (a6 : ∀ v, ‖σ v M.a₆‖ ≤ 1) :
    ∃ disk : ∀ v, AddSubgroup (M.map (σ v)).toAffine.Point,
    (∀ v P, P ∈ disk v ↔ P = 0 ∨
      ∃ (x y : Cp) (h : (M.map (σ v)).toAffine.Nonsingular x y), P = .some x y h ∧ (q:ℝ)^12 ≤ ‖x‖) ∧
    ∀ {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
      (idx : Fin d ≃ Col I (PairIndex I)) {Z : Type} [AddCommGroup Z]
      (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N) (base : Z →+ (I → B)),
    (∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z)) →
    ¬ q ∣ N → ∀ {K : I → Type} [∀ i, Fintype (K i)]
      (mark : ∀ i, K i → B) (aux : ∀ i, K i → Fin 3 → B)
      (away : FinitePlace F → Finset (Fin d → ZMod N)) {δ : ℝ}, δ ≤ 1 →
    Fintype.card (I ⊕ (Bool × Fin 2)) + 15 * ∑ i, Fintype.card (K i) ≤ N →
    let atp := fun v => hpWindowBallBad idx Q basis β base (AddMonoidHom.id B) (hpSlopeWindow mark aux)
      ((disk v).comap ((jetPointMap M (σ v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))
    ∀ w ∈ receivingPlaces F place, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → ZMod N × ZMod N =>
      x + orbitShiftRow idx a ∈ markedSplice place away atp w).card * ⌊(N:ℝ)^δ⌋₊ ≤
        Fintype.card ((I ⊕ (Bool × Fin 2)) → ZMod N × ZMod N) := by
  obtain ⟨disk,mem,free⟩ := markedReceiveDisk q g₂ g₃ σ aff inj M h1 h2 h3 h4 h6 a1 a2 a3 a4 a6
  refine ⟨disk,mem,?_⟩
  intro I _ _ N d _ idx Z _ Q basis β base row cop K _ mark aux away δ hd hn
  exact hpReceiveRate idx Q basis β β base (AddMonoidHom.id B) row (hpSlopeWindow mark aux)
    place away (fun _ _ h => h) _ (free N cop) hd ((hpSlopeWindowCard mark aux).trans hn)
#print axioms markedReceiveDiskRate
end Q484.HeightFull
