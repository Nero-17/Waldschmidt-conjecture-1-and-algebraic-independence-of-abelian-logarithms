import Q484.HeightFull.HpOrbitBall
import Q484.HeightFull.LongDiskPoles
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
open Q484.HeightDisk
include row in
theorem hpOrbitDiskRate {L : Type} (recv : Finset L) (ht : Function.Injective t)
    {G : L → Type} [∀ w, AddCommGroup (G w)]
    (ι : ∀ w, B →+ G w) (inj : ∀ w ∈ recv, Function.Injective (ι w))
    (H : ∀ w, AddSubgroup (G w))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [IsUltrametricDist Cp]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp] (cop : ¬ q ∣ N)
    (φ : ∀ w ∈ recv, parameterDisk q Cp ≃+ H w)
    {δ : ℝ} (hd : δ ≤ 1) (hn : Fintype.card J + 2 * ∑ i, Fintype.card (M i) ≤ N) :
    ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A =>
      x + orbitShiftRow e a ∈ hpOrbitBallBad e Q basis β p t pts
        ((H w).comap (ι w))).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → A) := by
  refine hpOrbitBallRate e Q basis β b p t row pts recv ht
    (fun w => (H w).comap (ι w)) ?_ hd hn
  intro w hw z hz he
  apply inj w hw
  rw [map_zero]
  exact longDiskFree q (H w) (φ w hw) N cop _ hz (by rw [← map_nsmul,he,map_zero])
#print axioms hpOrbitDiskRate
end
end Q484.Height
