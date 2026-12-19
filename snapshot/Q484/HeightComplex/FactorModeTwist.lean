import Q484.HeightComplex.FactorModeBasis
import Q484.HeightFull.TwistComplex

namespace Q484.Height.ComplexFactor
open Q484.Crystal MarkedProjection
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {d : ℕ} {I : Type} [LinearOrder I]
  (f : Col I (PairIndex I) ≃ Fin d)
  (Ω : Matrix (Fin 2) (Fin 2) ℂ)
  (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)

def pureExtend : I ⊕ (Bool × Fin 2) → Fin 2 → ℂ
  | .inl i => b i
  | .inr _ => 0

def centerExtend : ∀ i, Labels (upperMarks (I := I)) i → ℂ
  | .inl i, j => γ ⟨(i,j.val),j.property⟩
  | .inr _, j => Empty.elim j

def fullPeriods := analyticMatrix ((modeColumns I).trans f) Ω (pureExtend b) (centerExtend γ)

def twistAxis : Col I (PairIndex I) → ℂ
  | .scalar => 1
  | .fixed i j | .moving i j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  | _ => 0

def stopped (u : ℂ) := twistStoppedVector (fun p : PairIndex I => p.val.1)
  (fun p => p.val.2) u Ω b γ 0 ∘ f.symm

theorem stopped_analytic (hΩ : Ω.det = twistTau) (u : ℂ) :
    fullPeriods f Ω b γ *ᵥ flipLabel (columnFlip ∘ f.symm) (stopped f Ω b γ u) =
      modeTau • (twistAxis ∘ f.symm) := by
  let e := (modeColumns I).trans f
  let y := flipLabel (columnFlip ∘ f.symm) (stopped f Ω b γ u)
  obtain ⟨hs,hl,hc,hp⟩ := twist_stopped_coordinates
    (fun p : PairIndex I => p.val.1) (fun p => p.val.2) u Ω hΩ b γ 0
  have hy : y (e none) = twistTau := by
    simpa [y,e,modeColumns,flipLabel,columnFlip,stopped] using hs
  have hyL (i : I) : (fun t => y (logIndex e (.inl i) t)) = -(Ω.adjugate *ᵥ b i) := by
    funext t
    simp [y,e,logIndex,modeColumns,flipLabel,columnFlip,stopped,hl]
  have hyP (c : Bool) (j : Fin 2) :
      (fun t => y (logIndex e (.inr (c,j)) t)) = (fun t => Ω.adjugate t j) := by
    funext t
    cases c <;> simp [y,e,logIndex,modeColumns,flipLabel,columnFlip,stopped,
      (hp t j).1,(hp t j).2]
  change analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y = _
  funext k
  obtain ⟨a,rfl⟩ := e.surjective k
  rcases a with _ | (⟨i,t⟩|⟨i,j⟩)
  · rw [analytic_apply]
    change y (e none) = _
    rw [hy]
    simp [e,modeColumns,twistAxis,modeTau,twistTau]
  · change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y) (logIndex e i t) = _
    rw [analytic_log,hy]
    rcases i with i | ⟨c,j⟩
    · rw [hyL,Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_adjugate,hΩ,
        Matrix.smul_mulVec,Matrix.one_mulVec]
      simp [e,modeColumns,twistAxis,pureExtend,mul_comm]
    · rw [hyP]
      have h : (Ω *ᵥ (fun r => Ω.adjugate r j)) t =
          twistTau * (1 : Matrix (Fin 2) (Fin 2) ℂ) t j := by
        change (Ω * Ω.adjugate) t j = _
        rw [Matrix.mul_adjugate,hΩ]
        rfl
      rw [h]
      cases c <;> simp [e,modeColumns,twistAxis,pureExtend,modeTau,twistTau]
  · cases i with
    | inr _ => exact Empty.elim j
    | inl i =>
      change (analyticMatrix e Ω (pureExtend b) (centerExtend γ) *ᵥ y)
        (centerIndex e (.inl i) j) = _
      rw [analytic_center,hy]
      simp [e,y,centerIndex,centerExtend,modeColumns,flipLabel,columnFlip,stopped,hc,
        twistAxis,modeTau,twistTau,mul_comm]

end
end Q484.Height.ComplexFactor
