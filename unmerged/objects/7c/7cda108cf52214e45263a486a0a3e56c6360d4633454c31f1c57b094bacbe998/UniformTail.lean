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
theorem uniformTail {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) (c₁ : ℕ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S V I W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype I] [DecidableEq I] {d₀ : ℕ} (J : ℕ)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, CharZero (K w)] [∀ w, IsUltrametricDist (K w)] (σ : ∀ w, F →+* K w)
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d₀ → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d₀ → ℕ) → F) (sample : Finset I) (q B deleted : ℕ)
    (Hbudget A aMax M P : ℝ) (hM : 0 ≤ M) (hP : 0 ≤ P),
    let ρ := smoothR (seq j₀)
    let Y := JetIndex d₀ J × I
    let raw := fun u => productJet J (a u)
    let π := fun v => productPerm d₀ J (shift v)
    let op := fun v u => waveShear (π v) (productJet J (poly u))
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    (deleted:ℝ)*ρ^31 ≤ Fintype.card Y →
    ActualTailTrimResult J K σ row col scale idx x shift poly a sample q B c₁ deleted ρ Hbudget A aMax M P →
    ActualTailTrimWith J K σ row col scale idx x shift poly a sample q B c₁ deleted ρ Hbudget A aMax M P
      (fun U corr lift =>
        ∃ T : Matrix Y Y F, corr = (fun v => waveShear (π v) T) ∧
        ∀ (marks : MarkIndex I₀ J₀ → ℤ) {length s : ℕ} (H₀ N : ℕ) (radius : ℝ)
          (digits : Fin (length*s) × Bool → ℤ → List S),
          RealizedRegister (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀) loss C₁ E z t₀
            row col scale idx marks H₀ N radius digits K σ x op raw U T π lift deleted q e M P ∧
          TrimmedWordSample row col scale idx r H₀ N radius digits K σ x op raw U corr lift M P) := by
  filter_upwards [uniformRealized hm hdeg hr hlg hk hdim₀ ha₀ hC loss power hloss hlog t₀ c₁
    hc₀ hc hz hz₀ hCz hE I₀ J₀ r] with j₀ price
  intro F Base S V I W _ _ _ _ _ _ _ _ d₀ J K _ _ _ σ row col scale idx x shift poly a sample q B deleted
    Hbudget A aMax M P hM hP ρ Y raw π op e hdel result
  obtain ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,pair⟩ := result
  refine ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,
    ⟨T,rfl,?_⟩,pair⟩
  intro marks length s H₀ N radius digits
  let corr := fun v => waveShear (π v) T
  exact ⟨price (Base := Base) row col scale idx marks H₀ N radius digits K σ x op raw U T π lift deleted q e M P
    (trimmed_sample_of_pair (Base := Base) row col scale idx r marks H₀ N radius digits K σ x op raw U corr lift
      deleted q e M P hM hP den rank pair) hT rk hdel,
    trimmed_word_of_pair row col scale idx r H₀ N radius digits K σ x op raw U corr lift M P hM pair⟩
#print axioms uniformTail
end Q484.Signed

