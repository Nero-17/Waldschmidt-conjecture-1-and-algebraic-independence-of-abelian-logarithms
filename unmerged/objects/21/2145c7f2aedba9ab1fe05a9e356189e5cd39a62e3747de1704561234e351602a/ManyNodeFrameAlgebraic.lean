import Q484.JointCrystal.ManyNodeFrameAnalytic
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)



set_option Elab.async false
set_option quotPrecheck false
open Q484.Height.MarkedProjection
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)

local notation "s" => (columnFlip ∘ f.symm)
local notation "P" => (fullPeriods f Ω b γ)


variable (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ)
def manyNodeFrameCross : Cross I (PairIndex I) ℂ where
  toFun x j := -(χ (.inl j.val.1) (⟨j.val.2,j.property⟩ : upperMarks j.val.1) * x (j.val.1,0)) +
    q (.inl j.val.1) (⟨j.val.2,j.property⟩ : upperMarks j.val.1) * x (j.val.1,1)
  map_add' x y := by funext j; simp; ring
  map_smul' a x := by funext j; simp; ring

#print axioms manyNodeFrameCross
local notation "C₀" => (manyNodeFrameCross χ q)
local notation "T₀" => (manyNodeFrameBasis f Ω b γ C₀)
local notation "A₀" => (algebraicMatrix e χ q P s)

theorem manyNodeFrameAlgebraic (hΩ : Ω.det = modeTau) (x : Fin d → ℂ) :
    A₀ *ᵥ ((T₀)ᵀ *ᵥ x) = modeTau • flipLabel s x := by
  obtain ⟨hs,hl,hc,hm,hf⟩ := manyNodeFrameAnalytic f Ω b γ C₀ hΩ x
  let y := flipLabel s ((T₀)ᵀ *ᵥ x)
  funext l
  obtain ⟨a,rfl⟩ := (e).surjective l
  rw [algebraic_apply]
  rcases a with _ | (⟨i,t⟩|⟨i,j⟩)
  · change (P *ᵥ y) (f .scalar) = modeTau * flipLabel s x (f .scalar)
    unfold y
    rw [hs]
    simp [flipLabel,columnFlip]
  · rcases i with i | ⟨a,j⟩
    · change (P *ᵥ y) (f (.log i t)) = modeTau * flipLabel s x (f (.log i t))
      unfold y
      rw [hl]
      simp [flipLabel,columnFlip]
    · cases a
      · change (P *ᵥ y) (f (.fixed t j)) = modeTau * flipLabel s x (f (.fixed t j))
        unfold y
        rw [hf]
        simp [flipLabel,columnFlip]
      · change (P *ᵥ y) (f (.moving t j)) = modeTau * flipLabel s x (f (.moving t j))
        unfold y
        rw [hm]
        simp [flipLabel,columnFlip]
  · cases i with
    | inr _ => exact Empty.elim j
    | inl i =>
      let p : PairIndex I := ⟨(i,j.val),j.property⟩
      change (P *ᵥ y) (f (.center p)) + χ (.inl i) j * (P *ᵥ y) (f (.log i 0)) -
        q (.inl i) j * (P *ᵥ y) (f (.log i 1)) = modeTau * flipLabel s x (f (.center p))
      unfold y
      rw [hc,hl,hl]
      simp [flipLabel,columnFlip,manyNodeFrameCross,logPart,p]
      ring!

#print axioms manyNodeFrameAlgebraic
end
end Q484.JointCrystal
