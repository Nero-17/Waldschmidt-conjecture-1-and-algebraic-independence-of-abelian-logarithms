import Q484.SignedFull.MarkedFamilySupply
open Q484.Scales
namespace Q484.Signed
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Height Filter MvPolynomial
variable {E : Type} [Field E] [CharZero E]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def cmPointwise52 (row col : J → I) (e n : ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (x : MarkParam I J → E) : Prop :=
  ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
    ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
    ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
      let d := Fintype.card (MarkWord I J (2*r))
      let w := markNormalized row col (e:ℂ) (n:ℂ) U v z 0 0
      ∃ B : ℕ, 0 < B ∧
      (∀ j : ℕ → ℕ, (∀ᶠ l in atTop, markStopped r d w (cutoff B l) (level B d l) (j l)) →
        StoppedOrbit row col e n r w (cutoff B) j (level B d)) ∧
      ∃ D : ℕ, ∀ᶠ l in atTop, ∀ i : ℕ,
        markStopped r d w (cutoff B l) (level B d l) i →
        let W := markedStage r w (cutoff B l) (stageError d (level B d l)) i
        let scale := stageSize d (level B d l) i
        ∃ m, scale ≤ m ∧ m ≤ 2*scale ∧ ∃ t b : ℕ, t*b+1 ≤ m^D ∧
          CMMatrixBatch row col r f a x U W Φ (((2:ℝ)^(m^4))⁻¹) t b

theorem cmStopped52 {row col : J → I} {e n : ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {v : I → ℂ × ℂ} {z : J → ℂ}
    {x : MarkParam I J → E} (h : cmPointwise52 row col e n U v z x) :
    CMStoppedMatrices row col e n U v z x := by
  intro f hf hz a ha r c Φ read d w
  obtain ⟨B,hB,orb,D,localBatch⟩ := h f hf hz a ha r c read
  refine ⟨B,hB,?_⟩
  intro j stop W scale
  refine ⟨orb j stop,D,?_⟩
  filter_upwards [stop,localBatch] with l hl supply
  exact supply (j l) hl

#print axioms cmStopped52
end Q484.Signed
