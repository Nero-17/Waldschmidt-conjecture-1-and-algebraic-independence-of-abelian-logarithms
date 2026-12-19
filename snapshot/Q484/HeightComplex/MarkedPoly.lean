import Q484.HeightComplex.MarkedFactor
import Q484.HeightComplex.ApproxFamily

namespace Q484.Height
open ComplexFactor MvPolynomial Q484.Smooth NumberField Q484.Local
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem hpMarkedFamily {I ι X F : Type} [Fintype I] [Field F] [NumberField F]
    {K : I → Type} [∀ i, Fintype (K i)]
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I) (bits : ℕ)
    (A₀ : ι → ℂ) (A B : ι → I → ℂ) (h : ι → ∀ i, K i → ℤ)
    (q : ∀ i, K i → ℂ) (z t ζ : X → I → ℂ) (S γ : X → ∀ i, K i → ℂ)
    (a : X → MarkedProjection.Values (F := ℂ) K)
    (hne : ∀ x i j, S x i j ≠ 0)
    (hb : ∀ x i, (a x).B i = t x i - ζ x i)
    (hy : ∀ x i j, (a x).Y i j = torusY (S x i) (q i) (γ x i) (t x i) j)
    (M : ℕ) {D d : ℕ} {H U δ W G E : ℝ} (hU : 1 ≤ U) (hδ : 0 ≤ δ)
    (hW : 1 ≤ W) (hG : 0 ≤ G) (hH : 0 ≤ H) :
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
    (∀ u x, ‖eval (v x) (Y u)‖ * (U + δ)^Fintype.card I * ((1/2:ℝ)^M * 2) +
        ‖eval (v x) (Y u)‖ * (Fintype.card I * δ * (U + δ)^Fintype.card I) *
          ‖Complex.exp (eval (v x) (P u))‖ ≤ E) →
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
        2 / (2 : ℝ)^bits * (((d : ℝ) + 1)^Fintype.card (Unit × MarkedProjection.P K) * W^d) + E := by
  intro v L P Y hv hL hpoly hp hd hm he
  refine hpApproxFamily ρ ii hi bits P Y L v M _ hU hδ hW hv hG hL hpoly hp
    (fun u x => (markedFactor (A₀ u) (A u) (B u) (z x) (t x) (ζ x) (h u) q (S x)
      (γ x) (hne x) (a x) (hb x) (hy x)).2.2) ?_ ?_ he
  · intro u
    have h₁ : (Y u).totalDegree ≤ (∑ i, ∑ j, (h u i j).natAbs) :=
      (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
        torusPoly_degree _ _ (h u i))
    have h₂ := (markedLinear_cost (A₀ u) (B u) (h u) q).1
    exact (Nat.add_le_add (Nat.add_le_add h₁ le_rfl)
      ((Nat.mul_le_mul_left M h₂).trans (by simp))).trans (hd u)
  · intro u
    have h₁ : simplexMass (Y u) ≤ 1 := (simplexMass_prod _ _).trans
      (Finset.prod_le_one₀ (fun _ _ => simplexMass_nonneg _)
        (fun i _ => torusPoly_mass _ _ (h u i)))
    have h₂ := (markedLinear_cost (A₀ u) (B u) (h u) q).2
    refine le_trans (add_le_add ?_ le_rfl) (hm u)
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) h₁)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
        (max_le_max le_rfl h₂) _) (by positivity)) (by positivity) (by positivity)

#print axioms hpMarkedFamily
end Q484.Height
