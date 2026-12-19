import Q484.JointCrystal.ManyPairReceiveCoords
import Q484.JointCrystal.ManyPairGrid
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.HeightFull Q484.Crystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
variable {S L F K R G : Type} [Field L] [CharZero L] [Field F] [CharZero F]
  [DecidableEq F] [Algebra L F] [Field K] [CharZero K] [CommRing R] {N : ℕ}
  (W : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic]
set_option quotPrecheck false
local notation "D" => (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216))

theorem manyPairMovingXY (σ : F →+* K) (e : PowerSeries R →+* K)
    (P : G → ManyNodePoints D F N) (B : G → Option S × Fin 2 → F)
    (z : G) (hz : manyPairValid P z)
    (a₁ a₃ b₂ : Option S → PowerSeries R) (x y : Option S × Fin 2 → PowerSeries R)
    (h₁ : ∀ i, e (a₁ i) = σ ((W i).baseChange F).a₁)
    (h₃ : ∀ i, e (a₃ i) = σ ((W i).baseChange F).a₃)
    (h₂ : ∀ i, e (b₂ i) = σ ((W i).baseChange F).b₂)
    (coords : ∀ j : Option S × Fin 2,
      let Q := (entry75ShortBaseChange (W j.1) F).symm (P z j.1 j.2).val
      e (x j) = σ (affineCoords ((W j.1).baseChange F) Q false) ∧
      e (y j) = σ (affineCoords ((W j.1).baseChange F) Q true)) :
    let a := manyPairValues P B z
    (∀ j, σ (a.W j) = e (x j) + e (b₂ j.1)/12) ∧
    (∀ j, σ (a.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1)) := by
  intro a
  have pair (j : Option S × Fin 2) := manyPairReceiveCoords (W j.1) σ e
    (PowerSeries.C (a₁ j.1)) (PowerSeries.C (a₃ j.1)) (PowerSeries.C (b₂ j.1))
    (PowerSeries.C (x j)) (PowerSeries.C (y j)) 0 (P z j.1 j.2).val (hz _ _)
    (((W j.1).baseChange F).a₁/2)
    (by simpa using h₁ j.1) (by simpa using h₃ j.1) (by simpa using h₂ j.1)
    (by simpa using coords j)
  simp only [PowerSeries.constantCoeff_C] at pair
  exact ⟨fun j => (pair j).1,fun j => (pair j).2.1⟩

#print axioms manyPairMovingXY
end Q484.JointCrystal
