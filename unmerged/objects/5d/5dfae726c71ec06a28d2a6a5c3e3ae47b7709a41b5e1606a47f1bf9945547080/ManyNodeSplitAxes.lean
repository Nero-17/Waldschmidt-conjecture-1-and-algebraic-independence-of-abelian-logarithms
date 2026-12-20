import Q484.JointCrystal.ManyNodeSplitAnalytic
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)



set_option Elab.async false
set_option quotPrecheck false
open Q484.Height.MarkedProjection
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)

local notation "s" => (columnFlip ∘ f.symm)
local notation "P" => (manyNodeSplitPeriods f Ω₀ Ω b γ)


variable (χ q : ∀ i : I ⊕ (Bool × Fin 2), Labels (upperMarks (I := I)) i → ℂ)
local notation "C₀" => (manyNodeFrameCross χ q)
local notation "T₀" => (manyNodeSplitBasis f Ω₀ Ω b γ C₀)
local notation "A₀" => (algebraicMatrix e χ q P s)

theorem manyNodeSplitAlgebraic (h₀ : Ω₀.det = modeTau) (hΩ : Ω.det = modeTau) (x : Fin d → ℂ) :
    A₀ *ᵥ ((T₀)ᵀ *ᵥ x) = modeTau • flipLabel s x := by
  obtain ⟨hs,hl,hc,hm,hf⟩ := manyNodeSplitAnalytic f Ω₀ Ω b γ C₀ h₀ hΩ x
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

theorem manyNodeSplitAxes (h₀ : Ω₀.det = modeTau) (hΩ : Ω.det = modeTau) (l : Fin d) :
    A₀ *ᵥ symbolDirections T₀ l = flipLabel s (Pi.single l 1) := by
  have hdir : (T₀)ᵀ *ᵥ Pi.single l 1 = modeTau • symbolDirections T₀ l := by
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,symbolDirections,
      ← show modeTau = (2 * Real.pi * Complex.I : ℂ) from rfl,mul_div_cancel₀ _ tau_ne]
  have H := manyNodeSplitAlgebraic f Ω₀ Ω b γ χ q h₀ hΩ (Pi.single l 1)
  rw [hdir,Matrix.mulVec_smul] at H
  exact smul_right_injective _ tau_ne H

#print axioms manyNodeSplitAxes
end
end Q484.JointCrystal

