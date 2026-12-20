import Q484.SignedFull.SplitUniformLocalizedPrice
import Q484.SignedFull.ActualLocalizedPrice
import Q484.SignedFull.ActualGridScale
import Q484.SignedFull.ActualGridScaleCounts
import Q484.SignedFull.ActualVolume
import Q484.SignedFull.SplitActualVolumeTarget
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
theorem uniformScalePrice {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {η E z Cside C₁ c : ℝ}
    (ha₀ : 0 < exponent d k₁) (hη : 0 < η) (hz : 21 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (hc : 0 < c) (hCz : C₁ ≤ z) (loss : ℝ) (power : ℕ)
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hz₀ : 10*c ≤ z) :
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
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (target : Option ℝ),
    let S := relabelGroup g S₀
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*δ+z'
    let W₀ := (α × β → JetIndex d (jetOrder m))
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin (k₁*(⌈(X m)^3⌉₊*d)) → Fin N)
    ∀ (direction : (α → Fin d) → ℂ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S (deg i) η W)
    (hdist : Metric.infDist (WithLp.toLp 2 direction)
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (hindex : S.index = m) (hδ : δ ≤ 1)
    (p : ((P₁ → ZMod N) × W₀) × I₁) (j₀ : ↥F₁)
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I K}
    {height total modulus steps : ℕ}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (deg i) E target power loss Cside C₁ S₀ g direction
      (orbitEmbedding τ γ).toRingHom I letters₀ height total modulus steps)
    {n' s' : ℕ} (t : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ),
    orbitGoal τ γ t digits (stationPrice R₁ ((2:ℝ)^(P*R₁^(3*(2*z)+1)))
      (fun H' _ _ _ ca ci ch U V size err => ch = H' ∧ 0 ≤ U ∧ U = V ∧ U ≤ (2:ℝ)^((m:ℝ)^10) ∧
        size = max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + noise ∧ err = noise ∧
        ∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
          let q := sideMultiplier (fun j => ‖v j‖) D₁ (2*a₀*k₁) η
          0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m ∧ c₀*N^w*b = N^n ∧
          (∀ j, v j ≠ 0) ∧
          (D₁:ℝ)^(η+2*a₀*k₁*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
          ca = (c₀*N^w*(∏ j, q j))^F₁.card ∧ ci = (tileRows b (∏ j, q j))^F₁.card))
      I letters₀ height total modulus steps := by
  have hz₄₁ : 41 ≤ z := by
    have hc₁ : (130:ℝ) ≤ c := (by exact_mod_cast (show 130 ≤ 2*(k₁+65) by omega) :
      (130:ℝ) ≤ ((2*(k₁+65):ℕ):ℝ)).trans hc₀
    linarith
  filter_upwards [uniformLocalizedPrice hm hdeg hr hlg hk hdim₀ ha₀ hη hz hE hsideCost hC hc hCz loss,
    actualGridScale (floor_scale hm hdeg hr hlg) hk hdim₀,
    actualGridScaleCounts hm hdeg hr hlg hk hdim₀ ha₀ Cside hz₄₁,
    actualVolume hm hdeg hr hlg hk hdim₀ power hc₀ hz₀,
    actualVolumeTarget hm hdeg hr hlg k₁ d power hc₀ hz₀] with i price grid counts volume targetBound
  intro K F _ _ _ _ _ _ τ γ m R₁ R₀ α a₀ n β N D₁ Ξ _ _ S₀ g target S P Q x y z' δ bound noise W₀ P₁ F₁ I₁
    direction W hw hdist hindex hδ p j₀ I _ _ letters₀ height total modulus steps hlocal n' s' t digits
  obtain ⟨hJ₀,hR,hJ,hd,budget,hsize₀,hjet⟩ := grid
  obtain ⟨hs,hκ,hj,hf,hB',hpoly,ht,hR₀,hP⟩ := counts
  obtain ⟨hb₁,hH₁,hH,hsmall,hH',hv₀,hr₁,_,hb,ub,hvol⟩ := volume S hindex
  exact price τ γ S₀ g target power direction _ W hw hdist (targetBound hlocal hδ) hsmall p j₀ hJ₀
    hP hR hJ hd budget hsize₀ hb₁ le_rfl hH₁ hr₁ hvol hR₀ hv₀ hb hv₀ le_rfl ub le_rfl
    hs hκ hH hH' hj hf hB' hpoly ht hlocal t digits

#print axioms uniformScalePrice
end Q484.TraceNext.Split
