import Q484.CrystalFull.ChartManyScaled
import Q484.CrystalFull.PrincipalManyFamily

namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth NumberField Q484.Local MarkedProjection
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Matrix
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem hpManyLaurentFamily {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {n : ℕ}
    (E : I → EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E i) i (S i)) :
    ∃ (C₁ r₀ : I → ℝ) (d₀ : I → ℕ) (b h₀ : I → ℝ),
    (∀ i, 1 ≤ C₁ i ∧ 0 < r₀ i ∧ 0 ≤ b i ∧ 0 ≤ h₀ i) ∧
    ∀ (ι F : Type) [Field F] [NumberField F] (ρ : F →+* ℂ) (ii : F), ρ ii = Complex.I →
    ∀ (m : ℕ) (w : ι → BoundedFrequency n m) (X : Set (Fin n → ℂ))
      (M D d C T R : ℕ) (H U W G r : ℝ) (B₀ : I → ℝ),
    1 ≤ U → 1 ≤ W → 0 ≤ G → 0 ≤ H → 1 ≤ m → 1 ≤ M →
    W ≤ (2 * (m : ℝ)) ^ C → d ≤ C * M →
    (d : ℝ) + 1 ≤ (2 * (m : ℝ)) ^ C → 1 ≤ Real.log (2 * (m : ℝ)) →
    (C : ℝ) * (C + (Fintype.card (Unit × MarkedProjection.P K) : ℝ)) + 3 ≤
      Real.log 2 * Real.log (2 * (m : ℝ)) →
    2 + (Fintype.card I : ℝ) ≤ (2:ℝ)^R → 2 * U ≤ (2:ℝ)^R →
    (Fintype.card I + 4)*R + T + 1 ≤ M →
    let bits := familyBits m M
    let Z := periodForms e P₀ s
    let A₀ := fun u => modeCoeff P₀ (flipFrequency s (w u)) (e none)
    let A := fun u => modeA P₀ (flipFrequency s (w u)) e
    let B := fun u => modeB P₀ (flipFrequency s (w u)) e
    let h := fun u => modeH (flipFrequency s (w u)) e
    let q := fun i => (E i).q i
    let v := fun x : X => Z.manyChart E x
    let L := fun u i (z : ℂ) => elliptic (A u i) (B u i) (h u i) (q i)
      ((E i).sigmaRatio i z) z ((E i).ζ z)
    (∀ u i, FW.Hyp (periods i) (S i) (L u i) r (B₀ i)) →
    (∀ i, r ≤ r₀ i) → (∀ i, 1 ≤ B₀ i) →
    (∀ x ∈ X, Z.manySafe E x) →
    (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (Z.z i x)) →
    (∀ i, (M+1)*d₀ i ≤ D) →
    (∀ i, (FW.terms (S i) M).card * (C₁ i * B₀ i * h₀ i *
      (max 1 ((Fintype.card (Unit × MarkedProjection.P K) : ℝ)*b i*d₀ i))^M) ≤ H) →
    (∀ i, C₁ i * B₀ i ≤ U) →
    let P := fun u => markedLinear (A₀ u) (B u) (h u) q
    let Y := fun u => markedToric (h u)
    (∀ x j, ‖v x j‖ ≤ W) →
    (∀ u x, 8 * ‖eval (v x) (P u)‖ ≤ (M : ℝ)) →
    (∀ u, (∑ i, ∑ j, (h u i j).natAbs) + Fintype.card I * D + M ≤ d) →
    (∀ u, H^Fintype.card I * (((M : ℝ) + 1) *
      (max 1 (‖A₀ u‖ + ∑ i, ‖adjustedB (B u i) (h u i) (q i)‖))^M) +
        2 / (2 : ℝ)^bits ≤ Real.exp G) →
    (∀ u x, ‖eval (v x) (Y u)‖ ≤ U) →
    (∀ u x, ‖Complex.exp (eval (v x) (P u))‖ ≤ U) →
    ∃ Q : ι → MvPolynomial (Unit × MarkedProjection.P K) F,
      (∀ u, (Q u).totalDegree ≤ d) ∧
      (∀ u e, ∃ b c : ℤ, (2:F)^bits * (Q u).coeff e = (b:F) + (c:F) * ii) ∧
      (∀ (ψ : F →+* ℂ) u e, ‖ψ ((Q u).coeff e)‖ ≤ Real.exp G) ∧
      jointEnvelope (K := F) (fun r => ∃ u m, (Q u).coeff m = r) (G + bits * Real.log 2) ∧
      (∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((Q u).coeff m)) ∧
      0 < (2:ℕ)^bits ∧
      (∀ u m, IsIntegral ℤ ((↑((2:ℕ)^bits) : F) * (Q u).coeff m)) ∧
      ∀ u x, x ∈ X → ‖eval (Z.manyChart E x) (MvPolynomial.map ρ (Q u)) -
        Complex.exp (sourceModeLinear (w u) x)‖ ≤ (1/2 : ℝ)^T := by
  obtain ⟨C₁,r₀,d₀,b,h₀,hh,Hpoly⟩ := FW.chartManyFamily (d := n) periods E S fw hadd
  refine ⟨C₁,r₀,d₀,b,h₀,hh,?_⟩
  intro ι F inst nf ρ ii hi m w X M D d C T R H U W G r B₀ hU hW hG hH hm₀ hM hw hd₀ hc hl
    hlarge hn hu hT bits Z A₀ A B h q v L hL hr hB hs haw hD hmass hbound P Y hv hp hd hm hY hExp
  obtain ⟨hL',hpoly⟩ := Hpoly ι Z X L r B₀ M D H U hL hr hB hM hs haw hD hmass hbound
  exact hpManyChartFamily ρ ii hi E e P₀ s hP htor w X (fun x hx => (hs x hx).1)
    (fun x hx => (hs x hx).2.1) M (D := D) (T := T) (δ := U * (1/2 : ℝ)^M)
    hU (mul_nonneg (zero_le_one.trans hU) (by positivity)) hW hG hH hm₀ hM hw hd₀ hc hl hlarge
    le_rfl hn hu hT hv hL' hpoly hp hd hm hY hExp

#print axioms hpManyLaurentFamily
end
end Q484.Height


