import Q484.SignedFull.DirectUniformTotal
import Q484.SignedFull.CommonRegisterFamily
import Q484.SignedFull.DirectRegManyOrbit
import Q484.JointCrystal.ManyArithmeticSigned

namespace Q484.CrystalFull
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Signed Q484.Readout Q484.CompareFull Q484.JointCrystal
open Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
theorem many_arithmetic_register {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {Cside C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E) :
    ∀ᶠ j₀ in atTop,
    let m := seq j₀
    let ρ := smoothR m
    let P := (m:ℝ)*(deg j₀)^(2*exponent d k₁)
    let W₀ := P*ρ^(max (E+3) t₀)
    let δ := (2:ℝ)^(-2*(W₀*ρ^2))
    let radius := gridY m
    ∀ {F Base S Y W : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
      [Algebra Base F] [IsScalarTower ℚ Base F] [Fintype Y] [DecidableEq Y]
      [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
      (τ : F →ₐ[ℚ] ℂ) (g : F ≃ₐ[Base] F)
      (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
      (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
      (direction : (Fin k₁ → Fin d) → ℂ)
      (hfour : Four (relabelGroup g₀ S₀) (deg j₀) (heightLoss j₀) m direction)
      {H b N s : ℕ}
      (letters : S → Matrix Y Y (MvPolynomial W F)) (node : W → F)
      (loc : Q484.CompareFull.Split.LocalizedLetters (deg j₀) E (some t₀) power loss Cside C₁
        S₀ g₀ direction (orbitEmbedding τ g).toRingHom Y
        (fun a => (letters a).map (eval node)) H b N s)
      (digits : Fin (b*s) × Bool → ℤ → List S)
      (scalar : F) (out : Matrix (sliceEndpoint H b N s) Y F) (input : Matrix Y (sliceEndpoint H b N s) F)
      (w : Fin (b*s) × Bool → ℕ → F) (corr : Fin (b*s) × Bool → Matrix Y Y F)
      (u : Fin (b*s) × Bool → ℕ → ℤ)
      (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊),
    let op : Fin (b*s) × Bool → ℕ → Matrix Y Y (MvPolynomial W F) := fun t j => ((digits t (u t j)).map letters).prod
    let poly : Fin (b*s) × Bool → Matrix Y Y (MvPolynomial W F) := fun t => (∑ l ∈ waveIndices radius, (C (w t l) : MvPolynomial W F) • op t l) + (corr t).map C
    let φ := orbitEmbedding τ g
    ∀ (rank len : ℕ) (δ₀ R B : ℝ)
      (hl : ∀ t z, (digits t z).length ≤ len) (hlen : 1 ≤ len)
      (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y)
      (hcorr : ∀ t, ((corr t).map φ).rank ≤ rank)
      (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((b*s:ℕ):ℝ) ≤ ρ)
      (hx₀ : (Fintype.card Y : ℝ) ≤ 2^W₀) (hh₀ : (H:ℝ) ≤ 2^W₀)
      (hv₀ : ((waveIndices radius).card:ℝ) ≤ 2^W₀) (hr₀ : R ≤ 2^W₀)
      (hR : 0 ≤ R) (hB : 0 ≤ B) (hb₀ : B ≤ 2^W₀)
      (hw : ∀ t j, j ∈ waveIndices radius → ‖φ (w t j)‖ ≤ B)
      (ha : ∀ t i j, ‖φ (eval node (poly t i j))‖ + δ ≤ R)
      (ho : ∀ i j, ‖φ scalar * φ (out i j)‖ ≤ R)
      (hi : ∀ i j, ‖φ (input i j)‖ ≤ R),
    ∃ ca ci : ℕ, physicalTileShape m (deg j₀) d k₁ ca ci ∧
      RegisterModel (Fin H) (Fin ci) H b N s ca (m^11)
        ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
        ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-(P*ρ^t₀)))
        (fun i j => φ ((scalar • sliceMatrix (fun t => (poly t).map (eval node)) word out input) i j)) := by
  filter_upwards [Q484.TraceNext.Split.uniformFourPadding hm hdeg hr hlg hk hdim₀ ha₀ hsideCost hC loss power hloss hlog (some t₀)
    hc₀ hc hz hz₀ hCz (show 2*(2*(z+1)+1) ≤ E by linarith),
    actualSampleBounds hm hdeg hr hlg ha₀ hz hE t₀, hm.eventually (actualTotalFeeScale 0)] with j₀ price run fees
  intro m ρ P W₀ δ radius F Base S Y W _ _ _ _ _ _ _ _ _ _ τ g S₀ g₀ direction hfour H b N s
    letters node loc digits scalar out input w corr u hu op poly φ rank len δ₀ R B hl hlen hrank hcorr
    hl₀ hp₀ hx₀ hh₀ hv₀ hr₀ hR hB hb₀ hw ha ho hi
  obtain ⟨dim,_,_,v,⟨hh,hU,hUV,hbound,hs,he,hshape,hpad⟩,hmat,herr,hcost⟩ :=
    price τ g S₀ g₀ direction hfour loc radius digits
  have hh' : (Fintype.card v.H : ℝ) ≤ 2^W₀ := by rw [hh]; exact hh₀
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ :=
    run hl₀ hp₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB hU hUV hR
      hx₀ hh' hv₀ hb₀ hr₀ hbound hs he hmat
  have hsum (t) : (∑ j ∈ waveIndices radius, ‖φ (w t j)‖) ≤ (waveIndices radius).card * B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (hw t)
  obtain ⟨hnoise,hcore⟩ := cm_wave_bounds v w u hl hsum a₁ a₂
  obtain ⟨hfee,hpadding,hwidth⟩ := actualTotalFee (deleted:=0) fees.1 fees.2
    (1 : Matrix Y Y F) 1 (Equiv.refl _) (by simp) (by simp) (by simp) dim hlen hl₀ hrank
  rw [hh] at hpad
  have hword := cm_letter_fee v hl (fun _ _ a _ => ⟨herr a,hcost a⟩)
    ((Nat.mul_le_mul_left len (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))).trans hfee)
    (fun _ _ _ => hpadding _ _ _ hh hpad)
  have reg := orbit_polynomial_model (H:=H) (N:=N) v node scalar out input op w corr u hu
    (orbit_word_eval (digits:=digits) node letters (fun _ => rfl) u)
    _ rank (m^11) hword hcorr R δ ((2:ℝ)^(W₀*ρ^2)) ((2:ℝ)^((m:ℝ)^11))
    ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-(P*ρ^t₀)))
    hU (hUV ▸ hU) hR (by unfold δ; positivity) (by positivity) hnoise ha ho hi hcore
    a₃ a₄ a₅ a₆ a₇ a₈ a₉
  obtain ⟨blocks,change,right,left,model,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := reg.cm_fin hh
  refine ⟨_,_,hshape,?_⟩
  have hout : (out.map (C : F →+* MvPolynomial W F)).map (eval node) = out := by ext; simp
  have hin : (input.map (C : F →+* MvPolynomial W F)).map (eval node) = input := by ext; simp
  simp only [sliceMatrix_map,hout,hin] at h₆ h₇
  exact ⟨blocks,change,right,left,model,h₁,fun i j => (h₂ i j).trans hwidth,h₃,h₄,h₅,h₆,h₇⟩
#print axioms many_arithmetic_register
end Q484.CrystalFull

