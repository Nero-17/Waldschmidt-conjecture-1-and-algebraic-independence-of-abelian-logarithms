import Q484.ChartPhysical.MixedMass
import Q484.ChartPhysical.MixedBudget
import Q484.ChartPhysical.MixedCut
import Q484.MixedFull.MarkedDirections

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed Q484.PositiveSection Q484.Smooth
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main
open Q484.Arch Q484.TangentBase Q484.Scales Q484.Local MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem mixedRetained
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {σ T : Type} [Fintype σ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α T' B : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (hB : 0 ≤ B) (d a d₀ k e₁ : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rad := (R ^ ((b : ℝ) + 1))⁻¹
      let bound := (2 : ℝ)^⌈R^2⌉₊
      let prec := precision α (m j) (D j)
      let H := ⌈prec * R ^ ((d₀+7+2+6:ℕ):ℝ)⌉₊
      let s := ((d₀+7+2+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T' + (k : ℝ) + 70)⌉₊
      let ℓ := ⌈prec * R ^ (s + T' + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ 0 ≤ rad ∧ 1 ≤ bound ∧ rad ≤ eta ∧ ∀ [NeZero N],
      ∃ (cut : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        cut.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ x ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe)) Sᶜ) ∧
        generatorBalls (mixedGridGenerators (E := E) e ιe exp basis C) S eta rad bound ∧
        ∀ {F Ω : Type} [Field F] [Algebra K F]
          (P : Fin n → σ → MvPolynomial σ K)
          (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × σ)) F) (χ : Ω → T → ℤ)
          (x : Fin n ⊕ T → ℤ) (φ : F →ₐ[K] ℂ) (J order Q : ℕ) (v : Fin l → Fin l → ℂ),
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
          (∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^a) → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          (∀ u, ‖torusGridLinear ιe (χ u)‖ ≤ prec * R^(d₀+7)) →
          (∀ u, 1 + ‖markLinear ιe‖ * ‖∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)‖ *
            (1 + rad) ≤ bound) →
          1 ≤ (m j:ℝ)^e₁ → 2 * Real.pi ≤ (m j:ℝ)^e₁ →
          (∀ r, (∑ t, ‖v r t‖) * (2 * Real.pi) ≤ (m j:ℝ)^e₁) →
          ∀ u, retainedJets S eta ℓ H bits J v
            (conjugatePolynomial φ.toRingHom
              (nodeDiscPoly order (discParameter ((fun r => (x r : F)) ∘ e))
                (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) (q u)))
              (mixedGridGenerators (E := E) e ιe exp basis C) *
              markedTorusSymbol (markLinear ιe) (torusGridLinear ιe (χ u))
                (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) order) := by
  filter_upwards [mixed_grid_thickening hexp hs e ιe basis f i hi C hC scale hp] with b hb
  filter_upwards [hb, mixedMassScale scale hα hB e d a d₀ σ,
    mixedBudget scale hα hT hp l e₁ (d₀+7) 2 k b,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j ht hm hc hr
  intro R N eta rad bound prec H s bits ℓ
  have hn := ht.1
  have he := ht.2.1
  have hrho := ht.2.2.1
  have hR : 1 ≤ R := hr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hw : 1 ≤ bound := one_le_pow₀ (by norm_num)
  refine ⟨hn, he, by unfold rad; positivity, hw, hrho, ?_⟩
  intro instN
  obtain ⟨cut, S, hcut, htube, hbox, balls⟩ := @ht.2.2.2 instN
  refine ⟨cut, S, hcut, htube, balls, ?_⟩
  intro F Ω instF alg P q χ x φ J order Q v hM hD hq hQ ho hQ' hx hJ hχ hmark h1 hπ hv u
  obtain ⟨hdeg, hdeg', hmass⟩ := hm P (q u) φ.toRingHom order Q x hM hD (hq u)
    (hQ u) ho hQ' hx
  have ho' : (order:ℝ) ≤ prec * R^(d₀+7) := ho.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by unfold prec precision; positivity))
  obtain ⟨_, _, _, _, hret⟩ := hc _ (order + (Q + order*d)) order J eta eta
    ((m j:ℝ)^e₁) bound S (mixedGridGenerators (E := E) e ιe exp basis C)
    (markLinear ιe) (torusGridLinear ιe (χ u))
    (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) v hmass hdeg hdeg' ho'
    (hχ u) (hmark u) hw le_rfl balls hJ hrho he hbox h1 le_rfl hπ hv
  exact hret φ.toRingHom

end Q484.ChartPhysical
