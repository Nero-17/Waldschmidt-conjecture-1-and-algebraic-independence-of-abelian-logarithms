import Q484.HeightComplex.ScaledFamily
import Q484.HeightComplex.FactorModeGrid
import Q484.HeightComplex.ModeJet

namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth NumberField Q484.Local MarkedProjection
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Matrix
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace MarkedProjection
variable {I : Type} {K : I → Type} {n : ℕ}

def EllipticChart.sigmaRatio (E : EllipticChart K) (i : I) (z : ℂ) (j : K i) :=
  E.s i j * E.S (z + E.q i j) / (E.S z * E.S (E.q i j))

theorem ratio_affine (a : Values (F := ℂ) K) : ratio (point True a) = affine a := by
  funext j
  rcases j with ⟨_,_|j⟩ <;> simp [ratio,point,denom,affine]

end MarkedProjection

theorem hpChartFamily {I ι F : Type} [Fintype I] [Field F] [NumberField F]
    {K : I → Type} [∀ i, Fintype (K i)] {n m : ℕ}
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (E : EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (w : ι → BoundedFrequency n m) (X : Set (Fin n → ℂ))
    (h₀ : ∀ x ∈ X, ∀ i, E.S ((periodForms e P₀ s).z i x) ≠ 0)
    (h₁ : ∀ x ∈ X, ∀ i j, E.S ((periodForms e P₀ s).z i x + E.q i j) ≠ 0)
    (M : ℕ) {D d : ℕ} {H U δ W G : ℝ} (hU : 1 ≤ U) (hδ : 0 ≤ δ)
    (hW : 1 ≤ W) (hG : 0 ≤ G) (hH : 0 ≤ H)
    {C T R : ℕ} (hm₀ : 1 ≤ m) (hM : 1 ≤ M)
    (hw : W ≤ (2 * (m : ℝ)) ^ C) (hd₀ : d ≤ C * M)
    (hc : (d : ℝ) + 1 ≤ (2 * (m : ℝ)) ^ C)
    (hl : 1 ≤ Real.log (2 * (m : ℝ)))
    (hlarge : (C : ℝ) * (C + (Fintype.card (Unit × MarkedProjection.P K) : ℝ)) + 3 ≤
      Real.log 2 * Real.log (2 * (m : ℝ)))
    (hδ' : δ ≤ U * (1/2 : ℝ)^M) (hn : 2 + (Fintype.card I : ℝ) ≤ (2:ℝ)^R)
    (hu : 2 * U ≤ (2:ℝ)^R) (hT : (Fintype.card I + 4)*R + T + 1 ≤ M) :
    let bits := familyBits m M
    let Z := periodForms e P₀ s
    let A₀ := fun u => modeCoeff P₀ (flipFrequency s (w u)) (e none)
    let A := fun u => modeA P₀ (flipFrequency s (w u)) e
    let B := fun u => modeB P₀ (flipFrequency s (w u)) e
    let h := fun u => modeH (flipFrequency s (w u)) e
    let q := E.q
    let v := fun x : X => Z.chart E x
    let L := fun u i (x : X) => elliptic (A u i) (B u i) (h u i) (q i)
      (E.sigmaRatio i (Z.z i x)) (Z.z i x) (E.ζ (Z.z i x))
    let P := fun u => markedLinear (A₀ u) (B u) (h u) q
    let Y := fun u => markedToric (h u)
    (∀ x j, ‖v x j‖ ≤ W) →
    (∀ u j x, ‖L u j x‖ ≤ U) →
    (∀ u j, ∃ p : MvPolynomial (Unit × MarkedProjection.P K) ℂ,
      p.totalDegree ≤ D ∧ simplexMass p ≤ H ∧ ∀ x, ‖eval (v x) p - L u j x‖ ≤ δ) →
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
      ∀ u x, x ∈ X → ‖eval (Z.chart E x) (MvPolynomial.map ρ (Q u)) -
        Complex.exp (sourceModeLinear (w u) x)‖ ≤ (1/2 : ℝ)^T := by
  intro bits Z A₀ A B h q v L P Y hv hL hpoly hp hd hm hY hExp
  have H := hpScaledFamily ρ ii hi m A₀ A B h q
    (fun (x : X) i => Z.z i x) (fun x i => Z.t i x) (fun x i => E.ζ (Z.z i x))
    (fun x i => E.sigmaRatio i (Z.z i x)) (fun x i j => Z.γ i j x)
    (fun x => Z.values E x)
    (fun x i j => div_ne_zero (mul_ne_zero (E.hs i j) (h₁ x x.property i j))
      (mul_ne_zero (h₀ x x.property i) (E.hq i j)))
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    M (D := D) hU hδ hW hG hH hm₀ hM hw hd₀ hc hl hlarge hδ' hn hu hT
  simp only [ratio_affine] at H
  obtain ⟨Q,hq,hden,ha,hjoint,hclear,hpos,hint,herr⟩ := H hv hL hpoly hp hd hm hY hExp
  refine ⟨Q,hq,hden,ha,hjoint,hclear,hpos,hint,?_⟩
  intro u x hx
  rw [← flip_phase s (w u) x,mode_split P₀ (flipFrequency s (w u)) e hP htor
    (flipLabel s x) (Z.x x) (fun i => Z.z i x) (fun i => Z.t i x) (fun i j => Z.γ i j x)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
  exact herr u ⟨x,hx⟩

#print axioms hpChartFamily
end
end Q484.Height
