import Q484.ChartPhysical.MixedBudget
import Q484.ChartPhysical.MixedSourceCut

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed Q484.Smooth
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main
open Q484.Arch Q484.TangentBase Q484.Scales MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem mixedSourceRetained
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {σ T : Type} [Fintype σ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α T' : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (d₀ k e₁ : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rad := (R ^ ((b : ℝ) + 1))⁻¹
      let bound := (2 : ℝ)^⌈R^2⌉₊
      let prec := precision α (m j) (D j)
      let H := ⌈prec * R ^ ((d₀+2+6:ℕ):ℝ)⌉₊
      let s := ((d₀+2+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T' + (k : ℝ) + 70)⌉₊
      let ℓ := ⌈prec * R ^ (s + T' + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ 0 ≤ rad ∧ 1 ≤ bound ∧ rad ≤ eta ∧ ∀ [NeZero N],
      ∃ (cut : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        cut.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ x ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe)) Sᶜ) ∧
        generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U₀ C) S eta rad bound ∧
        ∀ {F Ω : Type} [Field F]
          (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × σ)) F)
          (L₀ : Ω → (Fin l → ℂ) →L[ℂ] ℂ) (J Q : ℕ) (v : Fin l → Fin l → ℂ),
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (Q:ℝ) ≤ prec * R^d₀ →
          J ≤ m j * ⌈R⌉₊ ^ (k+65) → (∀ u, ‖L₀ u‖ ≤ prec * R^d₀) →
          1 ≤ (m j:ℝ)^e₁ → 2 * Real.pi ≤ (m j:ℝ)^e₁ →
          (∀ r, (∑ t, ‖v r t‖) * (2 * Real.pi) ≤ (m j:ℝ)^e₁) →
          ∀ u (φ : F →+* ℂ), retainedJets S eta ℓ H bits J v
            (conjugatePolynomial φ (q u) (mixedSourceGenerators (E := E) e ιe exp basis U₀ C) *
              (fun y => Complex.exp (L₀ u y))) := by
  filter_upwards [mixed_source_thickening hexp hs e ιe basis U₀ f i hi C hC scale hp] with b hb
  filter_upwards [hb, mixedBudget scale hα hT hp l e₁ d₀ 2 k b] with j ht hc
  intro R N eta rad bound prec H s bits ℓ
  have he := ht.2.1
  have hrho := ht.2.2.1
  have hR : 0 < R := smoothR_pos _
  have hw : 1 ≤ bound := one_le_pow₀ (by norm_num)
  refine ⟨ht.1, he, by unfold rad; positivity, hw, hrho, ?_⟩
  intro instN
  obtain ⟨cut, S, hcut, htube, hbox, balls⟩ := @ht.2.2.2 instN
  refine ⟨cut, S, hcut, htube, balls, ?_⟩
  intro F Ω instF q L₀ J Q v hq hQ hQ' hJ hL h1 hπ hv u φ
  have hzero : ((0:ℕ):ℝ) ≤ prec * R^d₀ := by
    rw [Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans hQ'
  obtain ⟨_, _, _, _, hret⟩ := hc (q u) Q 0 J eta eta
    ((m j:ℝ)^e₁) bound S (mixedSourceGenerators (E := E) e ιe exp basis U₀ C)
    0 (L₀ u) 0 v (hq u) (hQ u) hQ' hzero (hL u)
    (by simpa only [norm_zero, zero_mul, add_zero] using hw)
    hw le_rfl balls hJ hrho he hbox h1 le_rfl hπ hv
  have ident : markedTorusSymbol 0 (L₀ u) 0 0 = (fun y => Complex.exp (L₀ u y)) := by
    funext y
    simp [markedTorusSymbol]
  rw [← ident]
  exact hret φ

end Q484.ChartPhysical
