import Q484.SignedFull.DirectUniformSingle
import Q484.SignedFull.RetainedSplitParameters
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

open Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.ReceivingFull
theorem uniformRetainedAllAccuracy {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d)
    (ha₀ : 0 < exponent d k₁) (budget : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (d₀ t : ℕ)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∃ C₁ z E : ℝ,
      ((d₀+7+2+8:ℕ):ℝ) ≤ C₁ ∧ ∀ t₀ : ℝ, 0 ≤ max (E+3) t₀ + 4 ∧
    ∀ b : ℕ, ∃ Cside : ℝ,
      (∀ P R : ℝ, 1 ≤ P → 8 ≤ R →
        let s := ((d₀+7+2+6:ℕ):ℝ) + 1
        let ℓ := ⌈P * R ^ (s + (max (E+3) t₀ + 4) + (t : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
        ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^Cside) ∧
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀)
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F)) (raw : S → Matrix Y Y F)
    (M P : ℝ)
    (sample : TrimmedSample (Base := Base) row col r marks H₀ N radius digits K σ x op raw 1
      (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P),
    RealizedRegister (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀) (budget+1) Cside C₁ E z t₀
      row col marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
      (fun _ _ => 0) 0 1 1 M P := by
  obtain ⟨c,C₁,z,E,_,hc₀,hc,hz,hz₀,hcost,hC,hCz,hE,_,_,_⟩ :=
    retainedSplitParameters k₁ d₀ t 0 0
  refine ⟨C₁,z,E,hcost,?_⟩
  intro t₀
  have hT : 0 ≤ max (E+3) t₀ + 4 := by linarith only [hE,hz,le_max_left (E+3) t₀]
  refine ⟨hT,?_⟩
  intro b
  let a := ((d₀+7+2+6:ℕ):ℝ) + 1 + (max (E+3) t₀ + 4) +
    (t : ℝ) + 70 + ((b:ℝ)+1) + 1
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨a+41,?_,?_⟩
  · intro P R hp hr
    exact retainedSideCost hp hr ha
  · exact uniformSingle hm hdeg hr hlg hk hdim₀ ha₀ (by positivity) hC budget power hloss hlog
      t₀ hc₀ hc hz hz₀ hCz hE I₀ J₀ r

#print axioms uniformRetainedAllAccuracy
end Q484.Signed.Direct

