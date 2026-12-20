import Q484.Upper.PhysicalModel
import Q484.SingleCrystal.ModelSelect

namespace Q484.SingleCrystal
open Q484.ExtensionsFull Q484.Quant
open Q484.General
open Q484.Local Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem digitalPairedRegister {F X W Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    (places : Finset (Ideal (𝓞 F)))
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial W F))
    (k d : ℕ) (coeffMass : ℝ)
    (hfamily : ∀ v ∈ places, ∀ (L₀ : List Ξ), L₀.length ≤ k * (3 * 2^k) → ∀ i j,
      let p := (L₀.map (letters v)).prod i j
      p.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) :
    ∀ {L Core A Rep : Type} [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ] [FiniteDimensional L F]
    [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
    {H m N s r bits U₀ M T m₂ size : ℕ}
    (imag : L) (himag : imag ^ 2 = -1)
    (G : Ideal (𝓞 F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (fiber : ∀ v ∈ places, ∀ (node : W → Fin size) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode Core A Rep U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hb₁ : b₁ + α ≤ B) (hk : 0 < k)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (height : WholeHeight bits U₀ M T r w c out input)
    (hrank : ∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r)
    (hcost : r ≤ r₁)
    (entryBound cap err scaleBound : ℝ) (digits width : ℕ)
    (herr : 0 ≤ err) (hb : 0 ≤ bound) (hB₁ : 0 ≤ B₁) (hs : 0 ≤ scaleBound)
    (hmass : 0 ≤ coeffMass)
    (hwidth : ⌊(Fintype.card A:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ width)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits),
    let P := fun v t z => ((digitsOf t z).map (letters v)).prod
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W F) • P v t (u t j)) + (c t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 (size : ℝ)) ^ d
    let dim := Fintype.card X
    let δ := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(k * (3 * 2^k)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ cap →
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ err →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
    let sample := fun v (node : W → Fin size) => algebraMap (𝓞 F) F a • (term v).map (eval (fun i => ((node i).val : F)))

    ∃ Y : Ideal (𝓞 F) → (W → Fin size) → (F →ₐ[ℚ] ℂ) →
      ((sliceWords m s × sliceEndpoint H m N s) × sliceEndpoint H m N s → ℂ),
    (∀ v i τ a b, entryRead a b (Y v i (conjEmbedding τ)) = star (entryRead a b (Y v i τ))) ∧
    (∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ),
      RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound cap 0
        (fun a b => entryRead a b (Y v i (φ.restrictScalars ℚ)))) ∧
    ∀ v ∈ places, ∀ i τ, pairedProlongation L τ →
      ‖(fun ab => τ (sample v i ab.1 ab.2)) - Y v i τ‖ ≤ err := by

  intro L Core A Rep _ _ _ _ _ _ _ _ _ _ _ H m N s r bits U₀ M T m₂ size imag himag G encode U r₁ x bound B₁ b₁ α B
    out input w c digitsOf u fiber hB hα hb₁ hk hu hmem hrep height hrank hcost
    entryBound cap err scaleBound digits width herr hb hB₁ hs hmass hwidth hentry hdigits
    P poly term opBound dim δ R coreBound hbudget htol a ha hne hscale sample
  exact selectPairedRegister (I := Rep) (J := Core) (A := Fintype.card A) (r := digits)
    (ρ := width) (B := entryBound) (budget := cap) imag himag places sample herr
    (physicalModel places letters k d coeffMass hfamily (L := L) (size := size)
      G encode U r₁ x bound B₁ b₁ α B out input w c digitsOf u fiber hB hα hb₁ hk hu hmem hrep
      height hrank hcost entryBound cap err scaleBound digits width hb hB₁ hs hmass hwidth hentry hdigits
      hbudget htol a ha hne hscale)

#print axioms digitalPairedRegister
end Q484.SingleCrystal
