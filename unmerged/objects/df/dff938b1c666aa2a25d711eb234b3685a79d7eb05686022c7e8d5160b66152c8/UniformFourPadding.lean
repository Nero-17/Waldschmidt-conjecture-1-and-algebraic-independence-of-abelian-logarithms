import Q484.SignedFull.UniformFourPrice
import Q484.SignedFull.ActualFourPrice
import Q484.SignedFull.ActualDirectedPad
namespace Q484.TraceNext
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
def physicalTileShape (m : ℕ) (degree : ℝ) (d k₁ ca ci : ℕ) : Prop :=
  let D₁ := ⌊degree⌋₊
  let a₀ := exponent d k₁
  let n := d^k₁
  let N := m^k₁
  let f := ⌈(X m)^3⌉₊^k₁
  ∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
          let q := sideMultiplier (fun j => ‖v j‖) D₁ (2*a₀*k₁) (1/2:ℝ)
          0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m ∧ c₀*N^w*b = N^n ∧
          (∀ j, v j ≠ 0) ∧
          (D₁:ℝ)^((1/2:ℝ)+2*a₀*k₁*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
          ca = (c₀*N^w*(∏ j, q j))^f ∧ ci = (tileRows b (∏ j, q j))^f

theorem uniformFourPadding {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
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
    (hlocal : LocalizedLetters (deg i) E target power loss C₁ S₀ g direction
      (orbitEmbedding τ γ).toRingHom I letters₀ height total modulus steps)
    {n' s' : ℕ} (t : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ),
    Fintype.card I = height*modulus^total ∧
    total = n*F₁.card ∧ modulus = N ∧
    orbitGoal τ γ t digits (stationPrice R₁ ((2:ℝ)^(P*R₁^(3*(2*z)+1)))
      (fun H' b' N' _ ca ci ch U V size err => ch = H' ∧ 0 ≤ U ∧ U = V ∧ U ≤ (2:ℝ)^((m:ℝ)^10) ∧
        size = max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + noise ∧ err = noise ∧
        physicalTileShape m (deg i) d k₁ ca ci ∧
        ch*ca*ci - H'*N'^b' ≤ ⌊((H'*N'^b':ℕ):ℝ)/R₁^3⌋₊))
      I letters₀ height total modulus steps := by
  have scal := floor_scale hm hdeg hr hlg
  filter_upwards [uniformFourPrice hm hdeg hr hlg hk hdim₀ ha₀ hC loss power hloss hlog target
    hc₀ hc hz hz₀ hCz hE, outer_dimensions scal hk hdim₀,
    actualDirectedPad scal (show 0 < k₁ by omega) (d^k₁) (show 0 < (1/2:ℝ) by norm_num) ha₀.le]
    with i price dim pad
  intro K F _ _ _ _ _ _ τ γ m R₁ R₀ α a₀ n β N Ξ _ _ S₀ g S P Q x y z' δ bound noise P₁ F₁
    direction hfour I _ _ letters₀ height total modulus steps hlocal n' s' t digits
  have card : Fintype.card I = height*modulus^total ∧ total = n*F₁.card ∧ modulus = N := by
    refine hlocal (fun X _ _ _ h b l _ => Fintype.card X = h*l^b ∧ b = n*F₁.card ∧ l = N) ?_
    intro _ _ _ _ _ _ _ _ _ _ G _ _ _ hN hβ s _ _ _ _ _ _ _ _ κ letters Z hi
      shift reg M₀ D' hDM h hem hdir hM hD e B hB qG hqG
    intros
    exact ⟨(dim S₀ qG hi hqG).2.2.2.2.2,rfl,rfl⟩
  obtain ⟨v,⟨hh,hu,huv,hb,hs,he,hpar⟩,rest⟩ := price τ γ S₀ g direction hfour hlocal t digits
  refine ⟨card.1,card.2.1,card.2.2,v,⟨hh,hu,huv,hb,hs,he,?_,?_⟩,rest⟩
  all_goals
    have hf : F₁.card = ⌈(X m)^3⌉₊^k₁ := by
      simp only [F₁,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun,β,α,Fintype.card_fin]
    rw [hf] at hpar
  · exact hpar
  have hdim : height*modulus^total = height*N^(n*⌈(X m)^3⌉₊^k₁) := by
    rw [card.2.2,card.2.1,hf]
  rw [hh,hdim]
  exact (pad hpar height).2
#print axioms uniformFourPadding
end Q484.TraceNext
