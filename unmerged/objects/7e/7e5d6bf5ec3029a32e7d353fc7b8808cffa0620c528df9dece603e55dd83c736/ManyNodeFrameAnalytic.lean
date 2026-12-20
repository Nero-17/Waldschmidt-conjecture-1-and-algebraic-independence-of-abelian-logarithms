import Q484.JointCrystal.ManyNodeFrameMap
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (c : Cross I (PairIndex I) ℂ)


set_option quotPrecheck false
open Q484.Height.MarkedProjection
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "T" => (manyNodeFrameBasis f Ω b γ c)
local notation "s" => (columnFlip ∘ f.symm)
local notation "P" => (fullPeriods f Ω b γ)

theorem manyNodeFrameAnalytic (hΩ : Ω.det = modeTau) (x : Fin d → ℂ) :
    let y := flipLabel s (Tᵀ *ᵥ x)
    (P *ᵥ y) (f .scalar) = modeTau * x (f .scalar) ∧
    (∀ i t, (P *ᵥ y) (f (.log i t)) = -modeTau * x (f (.log i t))) ∧
    (∀ j, (P *ᵥ y) (f (.center j)) =
      -modeTau * (x (f (.center j)) + c (logPart (x ∘ f)) j)) ∧
    (∀ t j, (P *ᵥ y) (f (.moving t j)) = modeTau * x (f (.moving t j))) ∧
    (∀ t j, (P *ᵥ y) (f (.fixed t j)) = modeTau * x (f (.fixed t j))) := by
  intro y
  have hs : y (e none) = modeTau * x (f .scalar) := by
    change y (f .scalar) = _
    simpa [y,flipLabel,columnFlip] using manyNodeFrameScalar f Ω b γ c x hΩ
  have hl (i : I) : (fun t => y (logIndex e (.inl i) t)) =
      -(Ω.adjugate *ᵥ (fun r => x (f (.log i r)) + x (f .scalar) * b i r)) := by
    funext t
    change y (f (.log i t)) = _
    simp [y,flipLabel,columnFlip,manyNodeFrameMap,periodMap,jetMap,manyNodeFrameMark]
  have hp (a : Bool) (j : Fin 2) :
      (fun t => y (logIndex e (.inr (a,j)) t)) =
        Ω.adjugate *ᵥ (fun r => x (logIndex e (.inr (a,j)) r)) := by
    funext t
    cases a <;> simp [y,flipLabel,logIndex,modeColumns,columnFlip,manyNodeFrameMap,
      periodMap,jetMap]
  have hP (a : Bool) (t j : Fin 2) : (P *ᵥ y) (logIndex e (.inr (a,j)) t) =
      modeTau * x (logIndex e (.inr (a,j)) t) := by
    unfold fullPeriods
    rw [analytic_log,hp,mulVec_mulVec,mul_adjugate,hΩ,smul_mulVec,one_mulVec]
    simp [pureExtend]
  refine ⟨?_,?_,?_,fun t j => hP true t j,fun t j => hP false t j⟩
  · change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y) (e none) = _
    rw [analytic_apply]
    exact hs
  · intro i t
    change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y) (logIndex e (.inl i) t) = _
    rw [analytic_log,hs,hl,mulVec_neg,mulVec_mulVec,mul_adjugate,hΩ,smul_mulVec,one_mulVec]
    simp [pureExtend]
    ring
  · intro j
    change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y)
      (centerIndex e (.inl j.val.1) ⟨j.val.2,j.property⟩) = _
    rw [analytic_center e Ω (pureExtend b) (centerExtend γ) y (.inl j.val.1) ⟨j.val.2,j.property⟩,hs]
    simp [y,centerIndex,modeColumns,centerExtend,flipLabel,columnFlip,manyNodeFrameMap,
      periodMap,jetMap,manyNodeFrameMark]
    ring

#print axioms manyNodeFrameAnalytic
end
end Q484.JointCrystal
