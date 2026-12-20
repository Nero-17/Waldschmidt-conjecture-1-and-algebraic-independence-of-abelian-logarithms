import Q484.HeightFull.ChosenActualReceived
import Q484.HeightFull.ChosenPhysicalVelocity
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

def chosenPhysicalMoving (i : I) (r : Fin 3) :=
  jetAtPoint (y i) (σ g₂ / 2)
    (fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (.log i a)) (![2,0,1] r)

theorem chosenMovingPhysical :
    chosenActualMoving σ n g₂ (fun j s => shearMatrix row col z s (e j)) z y =
      chosenPhysicalMoving σ n g₂ y e := by
  funext i r
  unfold chosenActualMoving chosenPhysicalMoving
  have h := (chosenPhysicalVelocity row col z σ n e).1
  have he : chosenActualVelocity σ n (fun j s => shearMatrix row col z s (e j)) z i =
      fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (.log i a) :=
    funext fun j => funext (h i j)
  rw [he]

theorem chosenScalarPhysical (j : Fin d) :
    shearMatrix row col z .scalar (e j) =
      chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) .scalar := by
  have h := (chosenPhysicalShear row col z (σ (n:F)) (Pi.single (e j) 1)).1
  have he : shearMatrix row col z *ᵥ Pi.single (e j) 1 =
      (fun s => shearMatrix row col z s (e j)) := by
    simp [Matrix.mulVec_single]
    rfl
  rw [he] at h
  exact h

theorem chosenPurePhysical (i : Fin 2 ⊕ Fin 2) :
    chosenPowerEll (σ ∘ x) (σ (n:F)) (σ g₂)
      (fun j s => shearMatrix row col z s (e j)) (.inr i) =
    jetAtPoint ![σ (x (.inr (.inl (.inr i,1)))),σ (x (.inr (.inl (.inr i,2)))),
      σ (x (.inr (.inl (.inr i,0))))] (σ g₂/2)
      (fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (chosenAxis (.inr i) a)) := by
  unfold chosenPowerEll
  congr 1
  funext j a
  have h := (chosenPhysicalShear row col z (σ (n:F)) (Pi.single (e j) 1)).2.2.1 i a
  have he : shearMatrix row col z *ᵥ Pi.single (e j) 1 =
      (fun s => shearMatrix row col z s (e j)) := by
    simp [Matrix.mulVec_single]
    rfl
  rw [he] at h
  exact h
#print axioms chosenMovingPhysical
#print axioms chosenPurePhysical
end
end Q484.Signed.Direct
