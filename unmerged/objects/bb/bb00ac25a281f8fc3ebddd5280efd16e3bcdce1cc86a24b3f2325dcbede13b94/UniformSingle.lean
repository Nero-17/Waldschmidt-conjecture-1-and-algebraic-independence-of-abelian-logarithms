import Q484.SignedFull.UniformRealized
namespace Q484.Signed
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
theorem uniformSingle {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ)  {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S V Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (M P : ℝ)
    (sample : TrimmedSample (Base := Base) row col scale idx r marks H₀ N radius digits K σ x op raw 1
      (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P),
    RealizedRegister (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀) (loss+1) C₁ E z t₀
      row col scale idx marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
      (fun _ _ => 0) 0 1 1 M P := by
  filter_upwards [uniformRealized hm hdeg hr hlg hk hdim₀ ha₀ hC (loss+1) power hloss hlog t₀ 0
    hc₀ hc hz hz₀ hCz hE I₀ J₀ r] with j₀ price
  intro F Base S V Y W _ _ _ _ _ _ _ _
    row col scale idx marks length s H₀ N radius digits K _ σ x op raw M P sample
  exact price row col scale idx marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
    (fun _ _ => 0) 0 1 1 M P sample (by simp) (by simp) (by simp)

end Q484.Signed
