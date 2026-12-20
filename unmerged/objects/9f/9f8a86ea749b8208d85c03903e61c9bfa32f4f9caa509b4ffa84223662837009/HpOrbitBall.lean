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
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)

def hpOrbitBallBad (H : AddSubgroup B) : Finset Rows :=
  univ.filter fun z =>
    let a := hpOrbitInput Q basis β e (Multiplicative.ofAdd z)
    ∃ j, ∃ r ∈ orbitDeleted pts j,
      combined (p a.2.1) (fun s i => t (a.2.2 s i)) j - r ∈ H

theorem hpOrbitBallCover (H : AddSubgroup B) (z : Rows)
    (hz : z ∈ hpOrbitBallBad e Q basis β p t pts H) :
    ∃ j, ∃ r ∈ orbitDeleted pts j, orbitShiftActual e Q basis β p t z j - r ∈ H := by
  obtain ⟨j,r,hr,h⟩ := (mem_filter.mp hz).2
  exact ⟨j,r,hr,by cases j <;> exact h⟩

include row in
theorem hpOrbitBallRate {L : Type} (recv : Finset L) (ht : Function.Injective t)
    (H : L → AddSubgroup B) (hN : ∀ w ∈ recv, ∀ z ∈ H w, N • z = 0 → z = 0)
    {δ : ℝ} (hd : δ ≤ 1) (hn : Fintype.card J + 2 * ∑ i, Fintype.card (M i) ≤ N) :
    ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A =>
      x + orbitShiftRow e a ∈ hpOrbitBallBad e Q basis β p t pts (H w)).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  intro w hw x
  exact orbitShiftBallRate e Q basis β b p t row ht (H w) (hN w hw) (orbitDeleted pts) _
    hd ((orbitDeleted_card pts).trans hn) (hpOrbitBallCover e Q basis β p t pts (H w)) x

include row in
theorem hpOrbitBallLoci {L : Type} (recv : Finset L) (ht : Function.Injective t)
    (H : L → AddSubgroup B) (hN : ∀ w ∉ recv, ∀ z ∈ H w, N • z = 0 → z = 0)
    {c : ℕ} (hn : Fintype.card J + 2 * ∑ i, Fintype.card (M i) ≤ c) :
    ∃ loci : L → Rows → J → Finset A,
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ hpOrbitBallBad e Q basis β p t pts (H l) →
          ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) := by
  choose f hf ho using fun l hl x => orbitShiftBallLoci e Q basis β b p t row ht x
    (H l) (hN l hl) (orbitDeleted pts) _ (hpOrbitBallCover e Q basis β p t pts (H l))
  refine ⟨fun l => if hl : l ∉ recv then f l hl else (fun _ _ => ∅),?_,?_⟩
  · intro l hl x
    simp only [dif_pos hl]
    exact (hf l hl x).trans ((orbitDeleted_card pts).trans hn)
  · intro l hl x y hy hz hh
    simp only [dif_pos hl]
    exact ho l hl x y hy hz hh
#print axioms hpOrbitBallRate
#print axioms hpOrbitBallLoci
end
end Q484.Height
