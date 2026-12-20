import Q484.HeightFull.OrbitShiftBallRate
import Q484.HeightFull.OrbitDeleted
import Q484.HeightComplex.PoleOrbit
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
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

def hpWindowBallBad (H : AddSubgroup B) : Finset Rows :=
  univ.filter fun z =>
    let a := hpOrbitInput Q basis β e (Multiplicative.ofAdd z)
    ∃ j, ∃ r ∈ win j,
      combined (p a.2.1) (fun s i => t (a.2.2 s i)) j - r ∈ H

theorem hpWindowBallCover (H : AddSubgroup B) (z : Rows)
    (hz : z ∈ hpWindowBallBad e Q basis β p t win H) :
    ∃ j, ∃ r ∈ win j, orbitShiftActual e Q basis β p t z j - r ∈ H := by
  obtain ⟨j,r,hr,h⟩ := (mem_filter.mp hz).2
  exact ⟨j,r,hr,by cases j <;> exact h⟩

include row in
theorem hpWindowBallRate {L : Type} (recv : Finset L) (ht : Function.Injective t)
    (H : L → AddSubgroup B) (hN : ∀ w ∈ recv, ∀ z ∈ H w, N • z = 0 → z = 0)
    {δ : ℝ} (hd : δ ≤ 1) (hn : (∑ j, (win j).card) ≤ N) :
    ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A =>
      x + orbitShiftRow e a ∈ hpWindowBallBad e Q basis β p t win (H w)).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  intro w hw x
  exact orbitShiftBallRate e Q basis β b p t row ht (H w) (hN w hw) (win) _
    hd hn (hpWindowBallCover e Q basis β p t win (H w)) x


#print axioms Q484.Height.hpWindowBallRate
end
end Q484.Height


