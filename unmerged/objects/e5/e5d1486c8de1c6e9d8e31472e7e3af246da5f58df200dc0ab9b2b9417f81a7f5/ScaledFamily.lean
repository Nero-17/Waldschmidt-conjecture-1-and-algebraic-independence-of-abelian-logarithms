import Q484.HeightComplex.MarkedPoly
import Q484.HeightComplex.FamilyScale
import Q484.HeightComplex.ApproxFamily

namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth NumberField Q484.Local
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem hpScaledFamily {I ι X F : Type} [Fintype I] [Field F] [NumberField F]
    {K : I → Type} [∀ i, Fintype (K i)]
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I) (m : ℕ)
    (A₀ : ι → ℂ) (A B : ι → I → ℂ) (h : ι → ∀ i, K i → ℤ)
    (q : ∀ i, K i → ℂ) (z t ζ : X → I → ℂ) (S γ : X → ∀ i, K i → ℂ)
    (a : X → MarkedProjection.Values (F := ℂ) K)
    (hne : ∀ x i j, S x i j ≠ 0)
    (hb : ∀ x i, (a x).B i = t x i - ζ x i)
    (hy : ∀ x i j, (a x).Y i j = torusY (S x i) (q i) (γ x i) (t x i) j)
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
    let v := fun x => MarkedProjection.ratio (MarkedProjection.point True (a x))
    let L := fun u i x => elliptic (A u i) (B u i) (h u i) (q i) (S x i) (z x i) (ζ x i)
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
      ∀ u x, ‖eval (v x) (MvPolynomial.map ρ (Q u)) -
        Complex.exp (A₀ u * (a x).X + ∑ i, (A u i * z x i + B u i * t x i +
          ∑ j, (h u i j : ℂ) * γ x i j))‖ ≤
        (1/2 : ℝ)^T := by
  intro bits v L P Y hv hL hpoly hp hd hm hY hExp
  have hT' : (Fintype.card I + 4)*R + (T+1) ≤ M := by omega
  obtain ⟨Q,hq,hden,ha,hjoint,hclear,hpos,hint,herr⟩ :=
    hpMarkedFamily ρ ii hi bits A₀ A B h q z t ζ S γ a hne hb hy M hU hδ hW hG hH
      hv hL hpoly hp hd hm (fun u x =>
        (family_scale_error (Fintype.card I) M hU hδ hδ' (hY u x) (hExp u x)).trans
          (family_scale_budget hU hn hu hT'))
  refine ⟨Q,hq,hden,ha,hjoint,hclear,hpos,hint,fun u x => (herr u x).trans ?_⟩
  have hr := family_rounding_budget hm₀ hM hW hw hd₀ hc hl hlarge
  have he : 1 / (2 : ℝ)^(2*M) ≤ (1/2:ℝ)^(T+1) := by
    rw [one_div, one_div, inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (show T+1 ≤ 2*M by omega))
  refine (add_le_add (hr.trans he) le_rfl).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

#print axioms hpScaledFamily
end Q484.Height
