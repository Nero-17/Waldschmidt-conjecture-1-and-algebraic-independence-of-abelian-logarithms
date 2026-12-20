import Q484.SignedFull.SplitUniformScalePrice
import Q484.SignedFull.SplitActualGridIndices
import Q484.SignedFull.ActualScalePrice
import Q484.SignedFull.ActualVolumeDistance
namespace Q484.TraceNext.Split
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 26000000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

open Q484.CompareFull Q484.Quant Q484.Spectral

/-- Transport the directional box estimate to the original alphabet and retain the two padding dimensions. -/
theorem uniformFourPrice {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {Cside C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (target : Option ℝ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop,
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K),
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let β := Fin ⌈(X m)^3⌉₊
    let N := m^k₁
    let D₁ := ⌊deg i⌋₊
    ∀ {Ξ : Type} [Nonempty β] [NeZero N] (S₀ : AddSubgroup ((α → Fin d) → ZMod N))
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
    let S := relabelGroup g S₀
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*δ+z'
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    ∀ (direction : (α → Fin d) → ℂ)
    (hfour : Four S (deg i) (heightLoss i) m direction)
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I K}
    {height total modulus steps : ℕ}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (deg i) E target power loss Cside C₁ S₀ g direction
      (orbitEmbedding τ γ).toRingHom I letters₀ height total modulus steps)
    {n' s' : ℕ} (t : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ),
    orbitGoal τ γ t digits (stationPrice R₁ ((2:ℝ)^(P*R₁^(3*(2*z)+1)))
      (fun H' _ _ _ ca ci ch U V size err => ch = H' ∧ 0 ≤ U ∧ U = V ∧ U ≤ (2:ℝ)^((m:ℝ)^10) ∧
        size = max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + noise ∧ err = noise ∧
        ∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
          let q := sideMultiplier (fun j => ‖v j‖) D₁ (2*a₀*k₁) (1/2:ℝ)
          0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m ∧ c₀*N^w*b = N^n ∧
          (∀ j, v j ≠ 0) ∧
          (D₁:ℝ)^((1/2:ℝ)+2*a₀*k₁*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
          ca = (c₀*N^w*(∏ j, q j))^F₁.card ∧ ci = (tileRows b (∏ j, q j))^F₁.card))
      I letters₀ height total modulus steps := by
  filter_upwards [uniformScalePrice hm hdeg hr hlg hk hdim₀ ha₀
    (show 0 < (1/2:ℝ) by norm_num) (show 21 ≤ z by exact le_trans (by norm_num) hz)
    hE hsideCost hC hc hCz loss power hc₀ hz₀,
    actualGridScale (floor_scale hm hdeg hr hlg) hk hdim₀,
    actualVolumeDelta hm hdeg ha₀ hz hE,
    actualVolumeDistance hm hdeg hr hlg hk hdim₀ hloss hlog E target] with i price grid delta dist
  intro K F _ _ _ _ _ _ τ γ m R₁ R₀ α a₀ n β N D₁ Ξ _ _ S₀ g S P Q x y z' δ bound noise P₁ F₁
    direction hfour I _ _ letters₀ height total modulus steps hlocal n' s' t digits
  have hind := Q484.CompareFull.Split.LocalizedLetters.actualGridIndices hlocal grid.1
  have hindex := hind.1
  let p := Classical.choice hind.2.1
  let j₀ := Classical.choice hind.2.2
  obtain ⟨W,hw,hdist⟩ := dist S direction hfour
  exact price τ γ S₀ g target direction W hw hdist hindex (delta target) p j₀ hlocal t digits

#print axioms uniformFourPrice
end Q484.TraceNext.Split
