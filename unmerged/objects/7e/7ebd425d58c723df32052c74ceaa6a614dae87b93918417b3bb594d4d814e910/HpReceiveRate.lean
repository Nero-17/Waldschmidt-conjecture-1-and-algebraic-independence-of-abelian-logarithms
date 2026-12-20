import Q484.HeightFull.MarkedSplice
import Q484.HeightFull.HpWindowBall
open NumberField IsDedekindDomain Q484.Local
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))
open MarkedProjection
variable (win : (I ⊕ (Bool × Fin 2)) → Finset B)

open Q484.HeightFull
include row in
theorem hpReceiveRate {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    (away : FinitePlace F → Finset Rows) (ht : Function.Injective t)
    (H : ↥(primesOverFinset place (𝓞 F)) → AddSubgroup B)
    (hN : ∀ v, ∀ z ∈ H v, N • z = 0 → z = 0)
    {δ : ℝ} (hd : δ ≤ 1) (hn : (∑ j, (win j).card) ≤ N) :
    let bad := markedSplice place away (fun v => hpWindowBallBad e Q basis β p t win (H v))
    ∀ w ∈ receivingPlaces F place, ∀ x, (univ.filter fun a : J → A =>
      x + orbitShiftRow e a ∈ bad w).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → A) := by
  intro bad
  intro w hw x
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
  unfold bad
  simp only [markedSpliceAt]
  exact hpWindowBallRate e Q basis β b p t row win univ ht H
    (fun w _ => hN w) hd hn v (mem_univ v) x
#print axioms hpReceiveRate
end
end Q484.Height

